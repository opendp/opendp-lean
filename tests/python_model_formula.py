"""Port of tests/python_api.py lines 5486-6591 (formula, grouped, joint, IV,
weight, offset, regression-view and factor fits) onto opendp.model.

Run: cd <repo> && OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python:tests python3 g_formula.py
"""
from python_model import *
import python_model
from fractions import Fraction
from itertools import product

# Mixed-fit status codes (MomentModelFit.fitMixedWith?; names of the old
# opendp.fitting status ladder).
FIXED_RANK, COMPONENT_RANK, NONCONVERGENCE, BOUNDARY, INTERIOR, NOISE_DOMINATED, UNAVAILABLE_COUNTS = range(7)


def coef(state):
    return [state.intercept, *state.states[0]["coefficients"][0]]


def gram(release, equation, basis, responses, squares=True):
    """The released Gram blocks of one equation, read product by product:
    A over the basis (tuples of columns, () the mass), B basis × responses,
    C responses × responses."""
    read = lambda *p: release.read(equation, *p)[0]
    A = np.array([[read(*a, *b) for b in basis] for a in basis])
    B = np.array([[read(*a, y) for y in responses] for a in basis])
    C = np.array([[read(a, b) for b in responses] for a in responses]) if squares else None
    return A, B, C


def residual(release, equation, basis, responses, H):
    """Residual cross products C - BᵀH - HᵀB + HᵀAH from the release; H is
    basis × responses."""
    A, B, C = gram(release, equation, basis, responses)
    H = np.asarray(H, dtype=float).reshape(len(basis), len(responses))
    return C - B.T @ H - H.T @ B + H.T @ A @ H


def same_states(a, b):
    return a.raw == b.raw


# 1. check_grouped_formula_fits (5486-5591): one random intercept by person.

def section_grouped_formula():
    def table(shifts, x=(-1., 1.), groups="ABCC"):
        return [{"person": ord(p), "x": t, "y": .25 + .5 * t + u + v * t}
                for p, u, v in zip(groups, shifts, (.25, -.25, .25, -.25), strict=True) for t in x]

    columns, keys = {"x": 1., "y": 2.}, {"person": "equality"}
    model = Model({"m": "y ~ x + (1 | person)"}, columns=columns, keys=keys, max_rows=48)
    records = table((-.5, -.5, .5, .5))
    fit = exact(model, records)
    state = fit["m"]
    check("random intercept: (intercept, slope) = (0.25, 0.5)", coef(state) == [.25, .5], coef(state))
    check("random intercept: status interior", state.status == INTERIOR, state.status)
    check("random intercept: person component 17/80, residual 1/10 exactly",
          state.covariance["parameters"] == [17 / 80, 1 / 10], state.covariance)
    # The same draw declared at scale 64: noise dominates the components,
    # the fixed effects are unchanged.
    high = model.release(fit.release.draw, 64.).fit()["m"]
    check("scale 64: status noise_dominated", high.status == NOISE_DOMINATED, high.status)
    check("scale 64: no component estimates", high.covariance["parameters"] is None, high.covariance)
    check("scale 64: same coefficients", coef(high) == coef(state), coef(high))
    bounds = [{"by": ["person"], "num_groups": 1, "per_group": 4, "exclusive": True}]
    noisy = model.fit(records, bounds=bounds, scale=2. ** -12)
    check("noisy fit = refit of its own release", noisy.refit(model.equations)["m"].raw == noisy["m"].raw)
    refit = fit.refit({"fixed": "y ~ x", "selected": "y ~ 1 + (1 | person)"})
    check("refit y ~ x: same coefficients, no variance components",
          coef(refit["fixed"]) == coef(state) and refit["fixed"].covariance is None and refit["fixed"].status is None)
    check("refit y ~ 1 + (1 | person) from the same release",
          refit["selected"].ok and refit["selected"].rank == 0 and refit["selected"].status == INTERIOR,
          refit["selected"].raw)
    deficient = table((-.5, -.5, .5, .5), x=(0., 0.))
    singletons = lambda rows: [dict(r, person=i) for i, r in enumerate(rows)]
    for name, rows, status in (("no person effect", table((0., 0., 0., 0.)), BOUNDARY),
                               ("one row per person", singletons(records), UNAVAILABLE_COUNTS),
                               ("constant x", deficient, FIXED_RANK),
                               ("constant x, one row per person", singletons(deficient), FIXED_RANK)):
        s = exact(model, rows)["m"]
        check(f"status of {name} = {status}", s.status == status and math.isfinite(s.intercept), (s.status, s.raw))
    # A numeric column is not a grouping key.
    check("(1 | x) does not compile",
          raises(lambda: Model({"m": "y ~ x + (1 | x)"}, columns=columns, keys=keys, max_rows=48).plan()))

    # Factor interaction with a random intercept (the pandas block), fitted
    # privately at a large allowance.
    factors = {"g": {"levels": ["A", "B"], "other": "B"}}
    rows = [{"person": ord(p), "g": level, "x": x, "y": .25 + .5 * x + u + v * x}
            for p, level, u, v in zip("ABCC", "ABAB", (-.5, -.5, .5, .5), (.25, -.25, .25, -.25), strict=True)
            for x in (-1., 1.)]
    fm = Model({"m": "y ~ x * factor(g) + (1 | person)"}, columns={"x": 1., "g": None, "y": 2.},
               factors=factors, keys=keys, max_rows=12)
    private = fm.fit(rows, bounds=bounds, privacy_loss=("zCDP", 1e8))
    r = private.refit({"a": "y ~ x + (1 | person)", "b": "y ~ 1 + (1 | person)",
                       "c": "y ~ 0 + x + (1 | person)", "d": "y ~ x"})
    check("factor fit refit y ~ x + (1 | person): interior", r["a"].status == INTERIOR, r["a"].raw)
    check("factor fit refit y ~ 1 + (1 | person): rank 0", r["b"].rank == 0, r["b"].raw)
    check("factor fit refit y ~ 0 + x + (1 | person): intercept 0", r["c"].intercept == 0., r["c"].raw)
    check("factor fit refit y ~ x: no variance components", r["d"].ok and r["d"].covariance is None)
    check("factor fit predictions finite", all(math.isfinite(v) for v in private.predict("m", rows)))
    try:
        fm.fit([{k: v for k, v in row.items() if k != "person"} for row in rows], bounds=bounds,
               privacy_loss=("zCDP", 1e8))
        missing = False
    except (KeyError, ValueError):
        missing = True
    check("fit without the person column fails", missing)


# 2. check_formula_residual_crossproducts (5594-5665).

def section_residual_crossproducts():
    columns = {"x": 1., "z": 1., "y": 3.}
    rows = [{"x": x, "z": z, "y": x + 2 * z} for x, z in product((-1., 1.), repeat=2)]
    source = Model({"s": "y ~ x + z"}, columns=columns, max_rows=4, response_gram=True)
    fit = exact(source, rows)
    r = fit.refit({"z": "y ~ z", "x": "y ~ x", "ridge": ("y ~ x", {"penalty": {"ridge": 2}})})
    check("projected y ~ z: coefficient 2", coef(r["z"]) == [0., 2.], coef(r["z"]))
    check("residual of y ~ z from the release = 4",
          close(residual(fit.release, "s", [(), ("z",)], ["y"], coef(r["z"])), [[4.]], 1e-12))
    yy, xy, xx = (fit.release.read("s", *p)[0] for p in (("y", "y"), ("x", "y"), ("x", "x")))
    check("Σy² - 4Σxy + 4Σx² = 20", yy - 4 * xy + 4 * xx == 20, (yy, xy, xx))
    swapped = Model({"s": "y ~ x + z"}, columns={"z": 1., "x": 1., "y": 3.}, max_rows=4, response_gram=True)
    sfit = exact(swapped, rows)
    sz = sfit.refit({"z": "y ~ z"})["z"]
    check("column order does not change y ~ z", sz.raw["states"] == r["z"].raw["states"])
    check("column order: residual of y ~ z = 4",
          close(residual(sfit.release, "s", [(), ("z",)], ["y"], coef(sz)), [[4.]], 1e-12))
    independent = Model({"x": "y ~ x"}, columns=columns, max_rows=4)
    ind = exact(independent, rows)["x"]
    check("a model without the response gram fits y ~ x the same", ind.raw["states"] == r["x"].raw["states"])
    check("residual of y ~ x = 16",
          close(residual(fit.release, "s", [(), ("x",)], ["y"], coef(r["x"])), [[16.]], 1e-12))
    check("ridge 2: slope 2/3", math.isclose(r["ridge"].coefficients["x"], 2 / 3, abs_tol=1e-15))
    check("residual of ridge 2 = 16 + 4/9",
          close(residual(fit.release, "s", [(), ("x",)], ["y"], coef(r["ridge"])), [[16 + 4 / 9]], 1e-12))

    # Two weighted responses: residual cross products of ridge fits from the
    # release equal the direct weighted residuals.
    data = [(x, z, 1 + x + 2 * z + .25 * x * z, 2 - x + z, 1 + (x > 0)) for x, z in product((-1., 1.), repeat=2)]
    names = ["x", "z", "a", "b", "w"]
    rows = [dict(zip(names, map(float, row))) for row in data]
    model = Model({"ab": "a + b ~ x * z"}, columns=dict(x=1., z=1., a=5., b=5., w=2.), nonnegative=["w"],
                  max_rows=8, weight="w", response_gram=True)
    private = model.fit(rows, bounds=ROW, privacy_loss=("zCDP", 1e8))
    x, z, a, b, w = np.array(data).T
    X = np.column_stack((np.ones(4), x, z, x * z))
    Y = np.column_stack((a, b))
    basis = [(), ("x",), ("z",), ("x", "z")]
    for alpha in (.25, 2.):
        s = private.refit({"r": ("a + b ~ x * z", {"penalty": {"ridge": alpha}})})["r"].states[0]
        H = np.column_stack((s["intercept"], s["coefficients"])).T
        got = residual(private.release, "ab", basis, ["a", "b"], H)
        check(f"private two-response residual cross products finite (ridge {alpha})",
              got.shape == (2, 2) and bool(np.all(np.isfinite(got))))
        e = exact(model, rows, {"r": ("a + b ~ x * z", {"penalty": {"ridge": alpha}})})
        se = e["r"].states[0]
        He = np.column_stack((se["intercept"], se["coefficients"])).T
        direct = (Y - X @ He).T @ (w[:, None] * (Y - X @ He))
        check(f"exact release: two-response residual = direct weighted residuals (ridge {alpha})",
              close(residual(e.release, "ab", basis, ["a", "b"], He), direct, 1e-12))
    joint = private.refit({"r": ("a + b ~ x * z", {"penalty": {"ridge": 2}})})["r"].states[0]
    single = private.refit({"b": ("b ~ x * z", {"penalty": {"ridge": 2}})})["b"].states[0]
    Hj = np.column_stack((joint["intercept"], joint["coefficients"])).T
    Hb = np.column_stack((single["intercept"], single["coefficients"])).T
    check("projection b ~ x * z = second response of the joint fit", close(Hb[:, 0], Hj[:, 1], 1e-12))
    check("its residual = joint residual [1][1]",
          close(residual(private.release, "ab", basis, ["b"], Hb),
                [[residual(private.release, "ab", basis, ["a", "b"], Hj)[1][1]]], 1e-12))


# 3. check_grouped_factor_set (5671-5786).

def section_grouped_factor_set():
    cases = list(product((-1, 1), (0, 1), (0, 1)))
    records, designs, responses = [], [], []
    for person in range(4):
        design, response = [], []
        for j, (x, g, h) in enumerate(cases):
            if j == person:
                continue
            y = x + 2 * g - 3 * h + 4 * x * g * h + person
            records.append({"id": person, "site": j if j % 2 == 0 else 2 ** 53 + 1, "x": float(x),
                            "g": "AB"[g], "h": "AB"[h], "y": float(y)})
            design.append([x, g, x * g, h, x * h, g * h, x * g * h])
            response.append(y)
        designs.append(np.array(design, float))
        responses.append(np.array(response, float))
    X, Y = np.concatenate(designs), np.concatenate(responses)
    Xw = np.concatenate([d - d.mean(axis=0) for d in designs])
    Yw = np.concatenate([y - y.mean() for y in responses])
    pooled = np.linalg.lstsq(np.c_[np.ones(len(Y)), X], Y, rcond=None)[0]
    within = np.linalg.lstsq(Xw, Yw, rcond=None)[0]
    formula = "y ~ x * factor(g) * factor(h)"
    factors = {n: {"levels": ["A", "B"], "other": "B"} for n in "gh"}
    keys = {"id": "equality", "site": "equality"}
    columns = {"x": 1., "g": None, "h": None, "y": 16.}
    model = Model({"pooled": formula, "within": formula + " + absorb(id)",
                   "mixed": formula + " + (1 | id) + (1 | site)"},
                  columns=columns, factors=factors, keys=keys, max_rows=40)
    fit = exact(model, records)
    check("pooled factor set = least squares (1e-12)", close(coef(fit["pooled"]), pooled, 1e-12), coef(fit["pooled"]))
    check("within factor set = demeaned least squares (1e-12)",
          close(fit["within"].states[0]["coefficients"][0], within, 1e-12) and fit["within"].intercept == 0.)
    check("seven terms in formula order",
          len(fit["pooled"].terms) == 7 and fit["pooled"].terms == fit["within"].terms == fit["mixed"].terms,
          fit["pooled"].terms)
    check("mixed: fixed effects = pooled least squares, components estimated",
          close(coef(fit["mixed"]), pooled, 1e-12) and fit["mixed"].covariance["parameters"] is not None)
    # The treatment-coded columns are literally numeric 0/1 markers.
    numeric = [dict(r, g=float(r["g"] == "B"), h=float(r["h"] == "B")) for r in records]
    direct = Model({"e": "y ~ x * g * h + (1 | id) + (1 | site)"},
                   columns={"x": 1., "g": 1., "h": 1., "y": 16.}, keys=keys, max_rows=40)
    explicit = exact(direct, numeric)["e"]
    check("numeric 0/1 markers give the same variance components",
          close(explicit.covariance["parameters"], fit["mixed"].covariance["parameters"], 1e-12),
          (explicit.covariance, fit["mixed"].covariance))
    # Submodels from the same release.
    sub = fit.refit({"sub": "y ~ factor(g) * factor(h) + x", "subm": "y ~ x + factor(g) * factor(h) + (1 | id)"})
    g, h, x = X[:, 1], X[:, 3], X[:, 0]
    Xs = np.column_stack((np.ones(len(Y)), g, h, g * h, x))
    ref = np.linalg.lstsq(Xs, Y, rcond=None)[0]
    check("projected y ~ factor(g) * factor(h) + x = least squares", close(coef(sub["sub"]), ref, 1e-12))
    check("projected mixed submodel: fixed effects = least squares, components estimated",
          close(coef(sub["subm"]), ref[[0, 4, 1, 2, 3]], 1e-12) and sub["subm"].status == INTERIOR,
          sub["subm"].raw)
    scale = 64.
    measurement = model.measurement(scale)
    gaussian = model.plan() >> dp.m.then_gaussian(scale=scale)
    b = model._bounds([{"by": ["id"], "num_groups": 1, "per_group": 8, "exclusive": True}])
    check("factor-set measurement map = plan then Gaussian",
          measurement.map(b).delta([0., 1.]) == gaussian.map(b).delta([0., 1.]))


# 4. check_joint_formula_fits (5792-5885).

def section_joint_formula():
    columns = dict(x=1., z=1., w=1., y=4., u=4.)
    rows = [dict(x=x, z=z, w=w, y=x + z, u=x + w) for x, z, w in product((-1., 1.), repeat=3)]
    joint = Model({"first": "y ~ x + z", "second": "u ~ x + w"}, columns=columns, max_rows=8)
    reorder = Model({"second'": "u ~ x + w", "first'": "y ~ x + z", "again": "y ~ x + z"}, columns=columns, max_rows=8)
    fj, fr = exact(joint, rows), exact(reorder, rows)
    check("joint y ~ x + z, u ~ x + w: 15 released coordinates", len(fj.release.draw) == 15, len(fj.release.draw))
    check("equation order and repeats do not change the draw", fj.release.draw == fr.release.draw)
    check("equation order and repeats do not change the map", joint.map(ROW) == reorder.map(ROW))
    # Mutual reverse regressions cover the same six moments.
    forward = Model({"yx": "y ~ x", "xy": "x ~ y"}, columns=columns, max_rows=8, response_gram=True)
    backward = Model({"xy": "x ~ y", "yx": "y ~ x"}, columns=columns, max_rows=8, response_gram=True)
    ff, fb = exact(forward, rows), exact(backward, rows)
    check("y ~ x and x ~ y: 6 coordinates in either order",
          len(ff.release.draw) == 6 and ff.release.draw == fb.release.draw, len(ff.release.draw))
    check("reverse regressions: same map in either order",
          all(forward.map([{"per_group": d}]) == backward.map([{"per_group": d}]) for d in (1, 2)))
    sf = forward.release(ff.release.draw, .25).fit()
    sb = backward.release(ff.release.draw, .25).fit()
    check("reverse regressions: same states in either order", all(sf[n].raw == sb[n].raw for n in sf))
    dense = Model({"d": "y + u ~ x + z + w"}, columns=columns, max_rows=8)
    check("y + u ~ x + z + w: 18 coordinates", len(exact(dense, rows).release.draw) == 18)
    draw = [v + (i + 1) / 1024 for i, v in enumerate(fj.release.draw)]
    release = joint.release(draw, .25)
    fitted = release.fit()
    reordered = reorder.release(draw, .25).fit()
    check("perturbed draw: reordered equations give the same states",
          reordered["first'"].raw["states"] == fitted["first"].raw["states"] == reordered["again"].raw["states"] and
          reordered["second'"].raw["states"] == fitted["second"].raw["states"])
    path = Model({"a": "y ~ x + z", "b": "u ~ x + w", "c": ("y ~ x + z", {"penalty": {"ridge": 2}}),
                  "d": "y ~ x + z"}, columns=columns, max_rows=8)
    check("a ridge equation adds no coordinates", exact(path, rows).release.draw == fj.release.draw)
    ps = path.release(draw, .25).fit()
    projected = release.fit({"c": ("y ~ x + z", {"penalty": {"ridge": 2}})})["c"]
    check("path states = joint states and the ridge refit",
          ps["a"].raw["states"] == fitted["first"].raw["states"] == ps["d"].raw["states"] and
          ps["b"].raw["states"] == fitted["second"].raw["states"] and ps["c"].raw["states"] == projected.raw["states"])
    for name, formula in (("first", "y ~ x + z"), ("second", "u ~ x + w")):
        alone = Model({name: formula}, columns=columns, max_rows=8)
        check(f"refit of {name} alone from the joint release = joint state",
              release.fit({name: formula})[name].raw == fitted[name].raw)
        check(f"{name} alone at scale 0 from its own draw = exact joint state",
              exact(alone, rows)[name].raw == fj[name].raw)
    # Both equations read the shared mass coordinate: variance scale² each.
    check("mass read of each equation: variance 1/16",
          release.read("first")[1] == release.read("second")[1] == 1 / 16, (release.read("first"), release.read("second")))
    check("refit y ~ w from the joint release fails alone", not release.fit({"r": "y ~ w"})["r"].ok)
    # Named equations, privately fitted.
    model = Model({"first": "y ~ x + z", "second": "u ~ x + w"}, columns=columns, max_rows=8)
    private = model.fit(rows, bounds=ROW, privacy_loss=("zCDP", 1e8))
    check("named fit: equation names", list(private) == ["first", "second"])
    check("named fit: predictions per equation",
          all(len(private.predict(n, rows)) == 8 for n in ("first", "second")))
    reversed_names = private.refit({"second": "u ~ x + w", "first": "y ~ x + z"})
    check("refit in another order: same states by name, new order",
          list(reversed_names) == ["second", "first"] and
          all(reversed_names[n].raw == private[n].raw for n in reversed_names))
    alpha2 = private.refit({"r": ("y ~ x", {"penalty": {"ridge": 2}}), "m": ("y ~ x", {"penalty": {"matrix": [[2]]}}),
                            "e": ("y ~ x", {"penalty": {"elastic_net": [0, 0]}})})
    check("matrix penalty [[2]] = ridge 2", alpha2["m"].raw["states"] == alpha2["r"].raw["states"])
    check("refit y ~ w fails alone", not private.refit({"r": "y ~ w"})["r"].ok)
    names = {"A": "y ~ x + z", "B": "u ~ x + w"}
    snapshot = Model(names, columns=columns, max_rows=8)
    names.clear()
    names.update({"B": "u ~ x + w", "A": "y ~ x + z"})
    snapped = exact(snapshot, rows)
    check("a model snapshots its equations", list(snapped) == ["A", "B"] and
          snapped["A"].coefficients == {"x": 1., "z": 1.} and snapped["B"].coefficients == {"x": 1., "w": 1.})


# 5. check_joint_compact_vector_sensitivity (5891-5927), with scalar columns
#    (the 8-wide vector field with one norm bound is a GAP).

def section_joint_compact():
    columns = {**{f"x{i}": 1. for i in range(8)}, "y": 1., "u": 1.}
    eqs = {"y": "y ~ " + " + ".join(f"x{i}" for i in range(8)), "u": "u ~ x0"}
    joint = Model(eqs, columns=columns, max_rows=20)
    reordered = Model({"u": eqs["u"], "y": eqs["y"], "y2": eqs["y"]}, columns=columns, max_rows=20)
    rows = [{**{f"x{i}": .5 * float(i == j or i == (j + 1) % 8) for i in range(8)}, "y": .25, "u": -.5}
            for j in range(8)]
    fj = exact(joint, rows)
    check("joint compact model: 56 coordinates", len(fj.release.draw) == 56, len(fj.release.draw))
    check("reordered: same draw and map",
          exact(reordered, rows).release.draw == fj.release.draw and joint.map(ROW) == reordered.map(ROW))
    release = joint.release(fj.release.draw, .25)
    for name in eqs:
        alone = Model({name: eqs[name]}, columns=columns, max_rows=20)
        check(f"refit of {name} from the joint release = its own exact fit",
              release.fit({name: eqs[name]})[name].raw == exact(alone, rows)[name].raw)
    x = np.array([[r[f"x{i}"] for i in range(8)] for r in rows])
    G = np.array([[release.read("y", f"x{i}", f"x{j}")[0] for j in range(8)] for i in range(8)])
    check("released feature Gram = XᵀX (1e-14)", close(G, x.T @ x, 1e-14))


# 6. check_instrumental_variables (5933-6080).

def section_instrumental_variables():
    columns = dict(x=1., z1=1., z2=1., d=5., y=21.)
    rows = []
    for x, z1, z2, v in product((-1., 1.), repeat=4):
        d = x + z1 + 2 * z2 + v
        rows.append(dict(x=x, z1=z1, z2=z2, d=d, y=1 + 2 * x + 3 * d + 2 * v + 2 * z1 - z2))
    formulas = {"iv": "y ~ x + iv(d, z1 + z2)", "first": "d ~ x + z1 + z2",
                "reduced": "y ~ x + z1 + z2", "ols": "y ~ x + d"}
    one = Model({"iv": formulas["iv"]}, columns=columns, max_rows=16)
    redundant = Model({k: v for k, v in formulas.items() if k != "ols"}, columns=columns, max_rows=16)
    plan = Model(formulas, columns=columns, max_rows=16)
    f1, fr, fp = exact(one, rows), exact(redundant, rows), exact(plan, rows)
    check("first stage and reduced form add no coordinates to IV",
          f1.release.draw == fr.release.draw and one.map(ROW) == redundant.map(ROW))
    check("IV measurement map = redundant measurement map",
          one.measurement(1.).map(one._bounds(ROW)).delta([0., 1., 2.]) ==
          redundant.measurement(1.).map(redundant._bounds(ROW)).delta([0., 1., 2.]))
    check("IV draw size 20 (old layout 18), full model 20",
          len(f1.release.draw) == 20 and len(fp.release.draw) == 20, (len(f1.release.draw), len(fp.release.draw)))
    check("the IV release also carries Σd² = 112 and Σdy = 400",
          f1.release.read("iv", "d", "d")[0] == 112 and f1.release.read("iv", "d", "y")[0] == 400)
    check("IV refit from the full release = IV alone", fp.refit({"iv": formulas["iv"]})["iv"].raw == f1["iv"].raw)
    check("iv(d, z1 + z2) = (1, 2, 3)", close(coef(fp["iv"]), (1, 2, 3), 1e-12), coef(fp["iv"]))
    check("OLS y ~ x + d = (1, 5/3, 10/3)", close(coef(fp["ols"]), (1, 5 / 3, 10 / 3), 1e-12), coef(fp["ols"]))
    r = fp.refit({"single": "y ~ x + iv(d, z1)", "noint": "y ~ 0 + x + iv(d, z1 + z2)",
                  "noc": "y ~ 0 + iv(d, z1 + z2)"})
    check("iv(d, z1) = (1, 0, 5)", close(coef(r["single"]), (1, 0, 5), 1e-12), coef(r["single"]))
    check("no intercept: (0; 2, 3)",
          r["noint"].intercept == 0. and close(r["noint"].states[0]["coefficients"][0], (2, 3), 1e-12))
    check("no controls: intercept 0", r["noc"].intercept == 0.)
    # A perturbed release: 2SLS from the released reduced-form Gram.
    draw = [v + (i + 1) / 1024 for i, v in enumerate(fp.release.draw)]
    noisy = plan.release(draw, .25)
    state = noisy.fit()["iv"]
    basis = [(), ("x",), ("z1",), ("z2",)]
    a, B, _ = gram(noisy, "iv", basis, ["d", "y"], squares=False)
    h, q = B[:, 0], B[:, 1]
    b = np.column_stack((a[:, :2], h))
    expected = np.linalg.solve(b.T @ np.linalg.solve(a, b), b.T @ np.linalg.solve(a, q))
    check("noisy IV = 2SLS from the released reduced-form Gram (2e-12)", close(coef(state), expected, 2e-12))
    collinear = [dict(x=x, z1=z1, z2=z1, d=x + 3 * z1 + v, y=1 + 2 * x + 3 * (x + 3 * z1 + v) + 2 * v + z1)
                 for x, z1, v in product((-1., 1.), repeat=3)]
    check("collinear instruments: IV gives no state", not exact(one, collinear)["iv"].ok)
    failure = exact(plan, collinear)
    check("collinear instruments: only the IV equation fails",
          not failure["iv"].ok and all(failure[n].ok for n in ("first", "reduced", "ols")))
    unidentified = [dict(x=x, z1=z1, z2=z2, d=x, y=1 + 2 * x) for x, z1, z2 in product((-1., 1.), repeat=3)]
    check("d = x: IV gives no state", not exact(one, unidentified)["iv"].ok)
    for formula in ("y ~ iv(d, z1) + iv(d, z2)", "y ~ iv(d, missing)"):
        check(f"{formula} does not compile", raises(lambda: Model({"e": formula}, columns=columns, max_rows=16).plan()))
    for formula in ("y ~ iv(d, z1 + z1)", "y ~ z1 + iv(d, z1)"):
        check(f"{formula}: no state (under-identified)", not exact(Model({"e": formula}, columns=columns,
                                                                         max_rows=16), rows)["e"].ok)
    # Structural residual of the IV state, from the release.
    gram_model = Model(formulas, columns=columns, max_rows=16, response_gram=True)
    gfit = exact(gram_model, rows)
    iv = gfit["iv"]
    res = residual(gfit.release, "ols", [(), ("x",), ("d",)], ["y"], coef(iv))
    check("structural residual of IV = 144", close(res, [[144.]], 1e-11), res)
    private = gram_model.fit(rows, bounds=ROW, privacy_loss=("zCDP", 1e12))
    check("private IV model: predictions per equation", all(len(private.predict(n, rows)) == 16 for n in formulas))
    check("private IV model: unchanged refit = fit", all(private.refit(gram_model.equations)[n].raw == private[n].raw
                                                         for n in formulas))
    check("private IV refit y ~ x + iv(d, z1): 2 coefficients",
          len(private.refit({"s": "y ~ x + iv(d, z1)"})["s"].terms) == 2)
    pres = residual(private.release, "ols", [(), ("x",), ("d",)], ["y"], coef(private["iv"]))[0][0]
    check("private IV structural residual finite", math.isfinite(pres))
    # A factor control with instruments.
    for row in rows:
        row["g"] = "A" if row["d"] - row["x"] - row["z1"] - 2 * row["z2"] < 0 else "B"
    factors = {"g": {"levels": ["A", "B"], "other": "B"}}
    fmodel = Model({"f": "y ~ x + factor(g) + iv(d, z1 + z2)", "y": "y ~ x"}, columns={**columns, "g": None},
                   factors=factors, max_rows=16)
    fstate = exact(fmodel, rows)["f"]
    check("factor(g) + iv: (-1, 2, 4, 3)", close(coef(fstate), (-1, 2, 4, 3), 1e-12), coef(fstate))
    check("factor(g) + iv: an indicator term of g", len(fstate.terms) == 3 and fstate.terms[1] == "factor(g)[B]",
          fstate.terms)


# 7. check_configured_equations (6086-6134).

def section_configured_equations():
    base = np.array(list(product((-1., 1.), repeat=4)))
    x, z1, z2, z3 = base.T
    d1, d2 = z1 + z3 + x * z1, z2 - z3 + x * z2
    y = 1 + x + 2 * d1 - 3 * d2 + x * z1 * z2
    rows = [dict(x=a, z1=b, z2=c, z3=e, d1=f, d2=g, y=h, u=2 * h + 1, g="lo" if e < 0 else "hi")
            for a, b, c, e, f, g, h in zip(x, z1, z2, z3, d1, d2, y)]
    columns = dict(x=1., z1=1., z2=1., z3=1., d1=3., d2=3., y=18., u=37., g=None)
    factors = {"g": {"levels": ["lo", "hi"], "other": "lo"}}
    equations = {"base": "y ~ x", "adjusted": ("y ~ x+d1", {"response_gram": True}),
                 "ridge": ("y ~ x+d1", {"penalty": {"ridge": 2}}), "iv": "y ~ x+iv(d1+d2,z1+z2+z3)",
                 "second": "u ~ x*factor(g)"}
    make = lambda eqs: Model(eqs, columns=columns, factors=factors, max_rows=16)
    model = make(equations)
    fit = exact(model, rows)
    Q, _ = np.linalg.qr(np.column_stack((np.ones(16), base)))
    X = np.column_stack((np.ones(16), x, d1, d2))
    expected = np.linalg.lstsq(Q.T @ X, Q.T @ y, rcond=None)[0]
    check("configured IV = 2SLS reference (1e-12)", close(coef(fit["iv"]), expected, 1e-12), coef(fit["iv"]))
    check("configured IV terms (x, d1, d2)", fit["iv"].terms == ["x", "d1", "d2"], fit["iv"].terms)
    for name, design in (("base", [x]), ("adjusted", [x, d1])):
        ref = np.linalg.lstsq(np.column_stack((np.ones(16), *design)), y, rcond=None)[0]
        check(f"configured {name} = least squares", close(coef(fit[name]), ref, 1e-12))
    gi = (z3 >= 0).astype(float)
    ref = np.linalg.lstsq(np.column_stack((np.ones(16), x, gi, x * gi)), 2 * y + 1, rcond=None)[0]
    check("configured u ~ x*factor(g) = least squares", close(coef(fit["second"]), ref, 1e-12))
    changed = dict(equations, ridge=("y ~ x+d1", {"penalty": {"ridge": 3}}))
    reordered = make(dict(reversed(tuple(changed.items()))))
    fr = exact(reordered, rows)
    # The plan's statistics are in a canonical order: a reordered model
    # releases the same draw, coordinate for coordinate.
    check("reversed order and ridge 3: the same draw and the same map",
          fr.release.draw == fit.release.draw and reordered.map(ROW) == model.map(ROW))
    rr = fit.refit(dict(reversed(tuple(changed.items()))))
    check("reversed order: same base state", rr["base"].raw == fit["base"].raw and list(rr)[-1] == "base")
    check("ridge 3 differs from ridge 2", rr["ridge"].raw["states"] != fit["ridge"].raw["states"])
    noisy = [v + (i + 1) / 8192 for i, v in enumerate(fit.release.draw)]
    nr = model.release(noisy, .125)
    check("noisy draw: reordered base = base", nr.fit(dict(reversed(tuple(changed.items()))))["base"].raw ==
          nr.fit()["base"].raw)
    requested = Model({"iv": equations["iv"]}, columns=columns, factors=factors, max_rows=16, response_gram=True)
    rfit = exact(requested, rows)
    res = residual(rfit.release, "iv", [(), ("x",), ("d1",), ("d2",)], ["y"], coef(rfit["iv"]))
    check("IV residual cross product = Σ(y - Xβ)² (1e-10)", close(res, [[np.sum((y - X @ expected) ** 2)]], 1e-10), res)
    # The old layout lacked d1·d2; this release carries the endogenous
    # products, so the structural OLS refits (and is least squares).
    ols = fit.refit({"r": ("y ~ x+d1+d2", {"response_gram": True})})["r"]
    check("y ~ x+d1+d2 refits from the IV release = least squares",
          close(coef(ols), np.linalg.lstsq(X, y, rcond=None)[0], 1e-12), coef(ols))
    check("y ~ iv(d1+d2,z1): no state (fewer instruments than endogenous)",
          not fit.refit({"r": "y ~ iv(d1+d2,z1)"})["r"].ok)


# 8. check_equation_weight_union (6140-6216).

def section_weight_union():
    rows = [dict(x=x, y=y, w=w, v=v) for x, y, w, v in
            [(-2., 1., 1., 4.), (-1., -1., 2., 1.), (1., 2., 4., 2.), (2., 5., 1., 3.)]]
    columns = dict(x=2., y=5., w=4., v=4.)
    equations = dict(w="y ~ x", v=("y ~ x", {"weight": "v"}),
                     plain=("y ~ x", {"weight": None, "response_gram": True}))
    make = lambda eqs, nonnegative=("w", "v"): Model(eqs, columns=columns, max_rows=4, fixed=True,
                                                     nonnegative=nonnegative, weight="w")
    model = make(equations)
    fit = exact(model, rows)
    # The fixed-size count is public: it is read exactly (no noise) though
    # the plan still carries its coordinate (16, old 15; that coordinate has
    # no sensitivity under replacement).
    check("the plain count of a fixed-size table reads exactly 4 with no variance",
          model.release([x + 1. for x in fit.release.draw], 1.).read("plain") == (4., 0.))
    reordered = make(dict(reversed(tuple(equations.items()))))
    duplicated = make(dict(equations, again=equations["w"]))
    fr, fd = exact(reordered, rows), exact(duplicated, rows)
    check("reordered and duplicated equations: same draw",
          fr.release.draw == fd.release.draw == fit.release.draw)
    check("reordered: states in reverse order",
          list(fr) == ["plain", "v", "w"] and all(fr[n].raw == fit[n].raw for n in equations))
    check("duplicated: the repeat equals w", fd["again"].raw["states"] == fit["w"].raw["states"])
    check("reordered and duplicated: same map at 0, 1, 2",
          all(reordered.map([{"per_group": d}]) == duplicated.map([{"per_group": d}]) == model.map([{"per_group": d}])
              for d in (0, 1, 2)))
    b = model._bounds(ROW)
    check("duplicated measurement map = plan measurement map (scale 100)",
          duplicated.measurement(100.).map(b).delta([0., 1., 2.]) == model.measurement(100.).map(b).delta([0., 1., 2.]))
    perturbed = model.release([x + (i % 3 - 1) / 8 for i, x in enumerate(fit.release.draw)], .125)
    noisy = perturbed.fit()
    for name, weight in (("w", "w"), ("v", "v"), ("plain", None)):
        weights = [r[weight] if weight else 1. for r in rows]
        mass = sum(weights)
        mx, my = [sum(w * r[k] for w, r in zip(weights, rows)) / mass for k in ("x", "y")]
        slope = (sum(w * (r["x"] - mx) * (r["y"] - my) for w, r in zip(weights, rows)) /
                 sum(w * (r["x"] - mx) ** 2 for w, r in zip(weights, rows)))
        st = fit[name]
        check(f"{name}: closed-form weighted slope and intercept",
              math.isclose(st.coefficients["x"], slope) and math.isclose(st.intercept, my - slope * mx))
        check(f"{name}: released mass = {mass}", fit.release.read(name)[0] == mass)
        m, sx, sy, sxx, sxy = (perturbed.read(name, *p)[0] for p in ((), ("x",), ("y",), ("x", "x"), ("x", "y")))
        mx, my = sx / m, sy / m
        slope = (sxy - m * mx * my) / (sxx - m * mx ** 2)
        ns = noisy[name]
        check(f"{name}: noisy fit = closed form from the released sums",
              math.isclose(ns.coefficients["x"], slope) and math.isclose(ns.intercept, my - slope * mx))
    # Break w's mass coordinate (found through reads): only w fails.
    draw = list(fit.release.draw)
    base = fit.release.read("w")[0]
    hits = []
    for j in range(len(draw)):
        moved = list(draw)
        moved[j] += 1.
        delta = model.release(moved, 0.).read("w")[0] - base
        if delta:
            hits.append((j, delta))
    check("w's mass reads one coordinate", len(hits) == 1, hits)
    (j, q), = hits
    draw[j] = -1. / q
    bad = model.release(draw, 0.)
    broken = bad.fit()
    check("negative w mass: w gives no state, v and plain unchanged",
          not broken["w"].ok and broken["v"].raw == fit["v"].raw and broken["plain"].raw == fit["plain"].raw)
    check("negative w mass is read as -1", bad.read("w")[0] == -1.)
    reverse = fit.refit({"xy": ("x ~ y", {"weight": None})})["xy"]
    alone = exact(Model({"xy": "x ~ y"}, columns=columns, max_rows=4, fixed=True, response_gram=True), rows)["xy"]
    check("x ~ y refits from the union = its own exact fit", reverse.raw["states"] == alone.raw["states"])
    short = exact(Model({"p": "y ~ x"}, columns=columns, max_rows=4, fixed=True), rows)
    check("x ~ y cannot refit from y ~ x alone (no Σy²)", not short.refit({"xy": "x ~ y"})["xy"].ok)


# 9. check_offset_column_layout (6222-6248).

def section_offset():
    columns = dict.fromkeys(("x", "o", "z", "y"), 4.)
    rows = [{"x": x, "o": x, "z": 3 * x, "y": y} for x, y in zip((-1., 0., 1.), (-2., 1., 4.))]
    formula = "y ~ x + offset(o)"
    model = Model({"o": (formula, {"penalty": {"ridge": 2}})}, columns=columns, max_rows=3, fixed=True,
                  response_gram=True)
    fit = exact(model, rows)
    state = fit["o"]
    check("offset, ridge 2: slope exactly 1", state.coefficients == {"x": 1.}, state.raw)
    check("unchanged refit = fit", fit.refit(model.equations)["o"].raw == state.raw)
    read = lambda *p: fit.release.read("o", *p)[0]
    check("Σ(y - o)² from the release = 11", read("y", "y") - 2 * read("o", "y") + read("o", "o") == 11.)
    # Residual of (y - o) on [1, x].
    A, B, _ = gram(fit.release, "o", [(), ("x",)], ["y"], squares=False)
    Bo = B - np.array([[read("o")], [read("x", "o")]])
    yo = read("y", "y") - 2 * read("o", "y") + read("o", "o")
    H = np.array(coef(state))[:, None]
    res = yo - 2 * (Bo.T @ H)[0, 0] + (H.T @ A @ H)[0, 0]
    check("residual cross product of the offset fit = 2", math.isclose(res, 2., abs_tol=1e-12), res)
    zero = fit.refit({"o": formula})["o"]
    check("offset, no penalty: slope exactly 2", zero.coefficients == {"x": 2.}, zero.raw)
    check("refit with ridge 2 = fit", fit.refit({"o": (formula, {"penalty": {"ridge": 2}})})["o"].raw == state.raw)
    pred = fit.refit({"o": formula}).predict("o", rows)
    check("predict adds the offset: the unpenalized fit predicts y exactly", close(pred, [r["y"] for r in rows], 1e-12),
          pred)


# 10. check_regression_views (6254-6349).

def section_regression_views():
    x = np.array([-2., -1., 0., 1., 2., 3.])
    z = np.array([1., -1., 2., 0., 1., -1.])
    o = z + 1
    y = 1 + 2 * x - z + o + np.array([0., 1., -.25, .5, -.5, 1.])
    w = np.arange(1., 7.)
    columns = {"x": 3., "z": 2., "o": 3., "y": 12., "w": 6.}
    records = [dict(zip(columns, map(float, r))) for r in zip(x, z, o, y, w)]
    penalty = np.array([[2., 1.], [1., 2.]])
    for intercept in (True, False):
        formula = "y ~ x+z+offset(o)" + ("" if intercept else " - 1")
        model = Model({"offset": (formula, {"penalty": {"matrix": penalty.tolist()}, "response_gram": True}),
                       "base": "y ~ x+z"}, columns=columns, max_rows=6, fixed=True, nonnegative=["w"], weight="w")
        fit = exact(model, records)
        X = np.column_stack((np.ones(6), x, z)) if intercept else np.column_stack((x, z))
        L = np.linalg.cholesky(penalty).T
        L = np.column_stack((np.zeros(2), L)) if intercept else L
        expected = np.linalg.lstsq(np.vstack((X * np.sqrt(w[:, None]), L)), np.r_[(y - o) * np.sqrt(w), 0., 0.],
                                   rcond=None)[0]
        state = fit["offset"]
        got = np.array(coef(state) if intercept else state.states[0]["coefficients"][0])
        check(f"weighted offset with matrix penalty = augmented least squares (intercept={intercept})",
              close(got, expected, 1e-12) and (intercept or state.intercept == 0.), got)
        pred = X @ expected + o
        check(f"predict = Xβ + o (intercept={intercept})", close(fit.predict("offset", records), pred, 1e-10))
        read = lambda *p: fit.release.read("offset", *p)[0]
        yo = read("y", "y") - 2 * read("o", "y") + read("o", "o")
        check(f"Σw(y - o)² from the release (intercept={intercept})", math.isclose(yo, np.dot(w, (y - o) ** 2)))
        basis = [(), ("x",), ("z",)] if intercept else [("x",), ("z",)]
        A, B, _ = gram(fit.release, "offset", basis, ["y"], squares=False)
        Bo = B - np.array([[read(*a, "o")] for a in basis])
        H = got[:, None]
        res = yo - 2 * (Bo.T @ H)[0, 0] + (H.T @ A @ H)[0, 0]
        check(f"weighted residual cross product with offset (intercept={intercept})",
              math.isclose(res, np.dot(w, (y - pred) ** 2), abs_tol=1e-12), res)
        check(f"refit with the same matrix = fit (intercept={intercept})",
              fit.refit({"offset": (formula, {"penalty": {"matrix": penalty.tolist()}})})["offset"].raw["states"] ==
              state.raw["states"])
    model = Model({"ridge": ("y ~ x+z", {"penalty": {"ridge": 2}})}, columns=columns, max_rows=6, fixed=True)
    fit = exact(model, records)
    check("ridge 2 = matrix 2I", fit.refit({"m": ("y ~ x+z", {"penalty": {"matrix": [[2, 0], [0, 2]]}})})["m"].raw[
        "states"] == fit["ridge"].raw["states"])

    # The contrast a·β: its estimate, and zero noise variance at scale 0.
    X = np.column_stack((np.ones(6), x, z))
    beta = np.linalg.lstsq(X, y, rcond=None)[0]
    a = np.array([.25, 1., -.5])
    for fixed in (True, False):
        model = Model({"c": ("y ~ x+z", {"response_gram": True, "variances": True})}, columns=columns, max_rows=6,
                      fixed=fixed)
        state = exact(model, records)["c"]
        check(f"contrast estimate a·β (fixed={fixed})", math.isclose(a @ np.array(coef(state)), a @ beta,
                                                                     abs_tol=1e-12))
        check(f"noise variances 0 at scale 0 (fixed={fixed})", state.variances == [0, 0, 0], state.variances)
        noisy_fit = model.fit(records, bounds=ROW, scale=.001)
        noisy = noisy_fit["c"]
        check(f"noise variances positive at scale 0.001 (fixed={fixed})",
              all(v > 0 for v in noisy.variances), noisy.variances)
        value, se = noisy_fit.contrast("c", {"1": .25, "x": 1., "z": -.5})
        cov = np.array(noisy.raw["noise_covariance"])
        check(f"contrast: value a·β and standard error √(aᵀΣa) (fixed={fixed})",
              math.isclose(value, a @ np.array(coef(noisy)), abs_tol=1e-12) and
              math.isclose(se, math.sqrt(a @ cov @ a), rel_tol=1e-12) and
              close(np.diag(cov), noisy.variances, 1e-15), (value, se))

    # Panels: within and between with one random intercept by id.
    groups = [np.array([[-1., 0., 1.], [1., 0., 5.], [2., 0., 7.]]),
              np.array([[0., 1., 6.], [2., 1., 10.]]), np.array([[3., 2., 12.]])]
    rows = [{"id": i, "x": r[0], "z": r[1], "y": r[2]} for i, g in enumerate(groups) for r in g]
    cols = {"x": 3., "z": 3., "y": 12.}
    panel = Model({"mixed": "y ~ x+z+(1 | id)", "within": "y ~ x+z+absorb(id)", "between": "y ~ x+z+between(id)"},
                  columns=cols, keys={"id": "equality"}, max_rows=12)
    pf = exact(panel, rows)
    within = pf["within"]
    check("within: rank 1, no intercept, coefficients (2, 0)",
          within.rank == 1 and within.intercept == 0. and close(within.states[0]["coefficients"][0], (2., 0.), 1e-12),
          within.raw)
    change = pf.predict("within", [{"id": 0, "x": 2., "z": 0., "y": 0.}, {"id": 0, "x": 1., "z": 0., "y": 0.}])
    check("within: predicted change from x = 1 to 2 is 2", math.isclose(change[0] - change[1], 2., abs_tol=1e-12))
    means = [g.mean(axis=0) for g in groups]
    got = pf.predict("between", [{"id": 0, "x": m[0], "z": m[1], "y": 0.} for m in means])
    check("between: predictions at group means = group mean responses", close(got, [m[2] for m in means], 1e-12), got)
    refit = pf.refit({"w": "y ~ x+z+absorb(id)"})
    check("within refit from the mixed release = within", refit["w"].raw["states"] == within.raw["states"])
    flat = Model({"p": "y ~ x+z"}, columns=cols, keys={"id": "equality"}, max_rows=12)
    check("a release without per-id statistics cannot fit the within model",
          not exact(flat, rows).refit({"w": "y ~ x+z+absorb(id)"})["w"].ok)


# 11. check_multiple_factor_interaction (6352-6449).

def section_multiple_factor_interaction():
    columns = {"g": None, "h": None, "y": 10.}
    factors = {"g": {"levels": ["A", "B"], "other": "B"}, "h": {"levels": ["C", "D"], "other": "D"}}
    rows = [{"g": g, "h": h, "y": y} for g, h, y in (("A", "C", 1.), ("B", "C", 2.), ("A", "D", 3.), ("B", "D", 5.))]
    formula = "y ~ factor(g) * factor(h)"
    model = Model({"m": formula}, columns=columns, factors=factors, max_rows=8, response_gram=True)
    fit = exact(model, rows)
    release = model.release(fit.release.draw, .25)
    state = release.fit()["m"]
    check("factor(g) * factor(h) = (1, 1, 2, 1)", close(coef(state), (1., 1., 2., 1.), 1e-12), coef(state))
    check("three terms: g, h, g:h indicators",
          len(state.terms) == 3 and state.terms[2] == f"{state.terms[0]}:{state.terms[1]}", state.terms)
    check("predictions = y", close(fit.predict("m", rows), [1., 2., 3., 5.], 1e-12))
    check("unknown labels predict at the 'other' levels (B, D): 5",
          close(fit.predict("m", [{"g": None, "h": "unknown", "y": 0.}]), [5.], 1e-12))
    exact_state = fit["m"]
    check("factor fit residual cross product = [[0]] (saturated cells)",
          close(exact_state.diagnostics["residual"], [[0.]], 1e-12), exact_state.diagnostics)
    check("an indicator product reads by level label: Σ B·D = 1",
          fit.release.read("m", "factor(g)[B]", "factor(h)[D]")[0] == 1.)
    extra = exact(model, rows + [{"g": None, "h": "unknown", "y": 7.}])["m"]
    check("an unknown row joins cell (B, D): its mean 6, fit (1, 1, 2, 2)",
          close(coef(extra), (1., 1., 2., 2.), 1e-12), coef(extra))
    weighted = Model({"m": formula}, columns={**columns, "w": 2.}, factors=factors, max_rows=8, nonnegative=["w"],
                     weight="w", response_gram=True)
    wfit = exact(weighted, [{**r, "w": 1.} for r in rows])
    check("weighted (w = 1) predictions = y", close(wfit.predict("m", [{**r, "w": 1.} for r in rows]),
                                                    [1., 2., 3., 5.], 1e-12))
    reversed_factors = {"h": factors["h"], "g": factors["g"]}
    same = Model({"m": formula}, columns=columns, factors=reversed_factors, max_rows=8, response_gram=True)
    check("factor declaration order does not change the fit",
          close(coef(exact(same, rows)["m"]), (1., 1., 2., 1.), 1e-12))
    private = model.fit(rows, bounds=ROW, privacy_loss=("zCDP", 1e12))
    check("private fit: unchanged refit = fit", private.refit(model.equations)["m"].raw == private["m"].raw)
    check("private fit (ρ=1e12): predictions within .01 of y",
          close(private.predict("m", rows), [1., 2., 3., 5.], .01), private.predict("m", rows))
    three = {**factors, "k": {"levels": ["E", "F"], "other": "F"}}
    triple = []
    for g, h, k in product((0, 1), repeat=3):
        y = 1 + 2 * g + 3 * h + 4 * k + 5 * g * h + 6 * g * k + 7 * h * k + 8 * g * h * k
        triple.append({"g": "AB"[g], "h": "CD"[h], "k": "EF"[k], "y": float(y)})
    full = ("y ~ factor(g)+factor(h)+factor(k)+factor(g):factor(h)+factor(g):factor(k)+factor(h):factor(k)"
            "+factor(g):factor(h):factor(k)")
    tm = Model({"t": full, "s": "y ~ factor(g)*factor(h)*factor(k)"}, columns={"g": None, "h": None, "k": None,
                                                                             "y": 40.}, factors=three, max_rows=8)
    tf = exact(tm, triple)
    check("three-factor saturated fit = 1..8 (1e-10)", close(coef(tf["t"]), range(1, 9), 1e-10), coef(tf["t"]))
    check("g*h*k predictions = y (1e-10)", close(tf.predict("s", triple), [r["y"] for r in triple], 1e-10))


# 12. check_factor_submodel_projection (6452-6591).

def section_factor_submodel():
    columns = {"g": None, "h": None, "y": 12.}
    factors = {"g": {"levels": ["g0", "g1"], "other": "g0"}, "h": {"levels": ["h0", "h1", "h2"], "other": "h0"}}
    rows = [{"g": g, "h": h, "y": y} for g, values in (("g0", (1., 4., 6.)), ("g1", (3., 12., 4.)))
            for h, y in zip(("h0", "h1", "h2"), values, strict=True)]
    full = Model({"m": "y ~ factor(g)*factor(h)"}, columns=columns, factors=factors, max_rows=6)
    enriched = Model({"m": "y ~ factor(g)*factor(h)", "h": "y ~ factor(h)"}, columns=columns, factors=factors,
                     max_rows=6)
    ff = exact(full, rows)
    # The coordinates are the same up to order (order: GAP, as in section 7).
    check("adding y ~ factor(h) adds no coordinates (12, up to order) and keeps the map",
          sorted(exact(enriched, rows).release.draw) == sorted(ff.release.draw) and len(ff.release.draw) == 12 and
          enriched.map(ROW) == full.map(ROW))
    release = full.release(ff.release.draw, .25)
    for name, formula, coefficients, regularized, predictions in (
            ("h", "y ~ factor(h)", (2., 6., 3.), (3.8, 2.8, .8), (2, 8, 5, 2, 8, 5)),
            ("g", "y ~ factor(g)", (11 / 3, 8 / 3), (4.2, 1.6), (11 / 3, 11 / 3, 11 / 3, 19 / 3, 19 / 3, 19 / 3))):
        r = release.fit({"s": formula, "r": (formula, {"penalty": {"ridge": 1}})})
        check(f"projected {formula} = {coefficients}", close(coef(r["s"]), coefficients, 1e-12), coef(r["s"]))
        check(f"projected ridge {formula} = {regularized}", close(coef(r["r"]), regularized, 1e-12), coef(r["r"]))
        check(f"{formula}: {len(coefficients) - 1} indicator terms, same in the ridge fit",
              len(r["s"].terms) == len(coefficients) - 1 and r["s"].terms == r["r"].terms)
        own = exact(Model({"s": formula}, columns=columns, factors=factors, max_rows=6), rows)
        check(f"{formula} predictions {predictions}", close(own.predict("s", rows), predictions, 1e-12))
    for formula, coefficients in (("y ~ factor(g)+factor(h)", (2 / 3, 8 / 3, 6, 3)), ("y ~ 1", (5.,))):
        s = release.fit({"s": formula})["s"]
        check(f"projected {formula} = {coefficients}", close(coef(s), coefficients, 1e-12), coef(s))
    extended = Model({"a": "y ~ x+x:factor(g)+x:factor(h)", "b": "y ~ 0+x+x:factor(g)",
                      "c": "y ~ 0+x:factor(g)", "d": "y ~ 0+x:factor(h)"},
                     columns={"x": 2., **columns}, factors=factors, max_rows=6)
    check("slopes by factor compile", extended.plan() is not None)

    # Two equations on different factors.
    jcols = {**columns, "u": 25.}
    jrows = [{**r, "u": 2 * r["y"] + 1} for r in rows]
    eqs = {"y": "y ~ factor(g)", "u": "u ~ factor(h)"}
    joint = Model(eqs, columns=jcols, factors=factors, max_rows=6)
    reorder = Model({"u": eqs["u"], "y": eqs["y"], "y2": eqs["y"]}, columns=jcols, factors=factors, max_rows=6)
    fj, fr = exact(joint, jrows), exact(reorder, jrows)
    check("joint factor equations: 9 coordinates (old partition layout: 10)", len(fj.release.draw) == 9,
          len(fj.release.draw))
    check("reordered factor equations: the same draw and the same map",
          fr.release.draw == fj.release.draw and reorder.map(ROW) == joint.map(ROW))
    check("joint fit = refit of its own release", fj.refit(eqs)["y"].raw == fj["y"].raw)
    gaussian = joint.plan() >> dp.m.then_gaussian(scale=100.)
    b = joint._bounds(ROW)
    check("joint measurement map = plan then Gaussian (scale 100)",
          joint.measurement(100.).map(b).delta([0., 1., 2.]) == gaussian.map(b).delta([0., 1., 2.]))
    draw = [v + (i + 1) / 1024 for i, v in enumerate(fj.release.draw)]
    retained = joint.release(draw, .25)
    states = retained.fit()
    for name, formula, factor in (("y", eqs["y"], "g"), ("u", eqs["u"], "h")):
        state = states[name]
        check(f"{name}: refit alone = joint state", retained.fit({name: formula})[name].raw == state.raw)
        # GAP: the released Gram of factor indicators cannot be read, so
        # the old "state = solve of the selected summary" is not checked.
    check("mass read of each equation: variance 2 × 0.25² = 1/8 (two count coordinates)",
          retained.read("y")[1] == retained.read("u")[1] == 1 / 8, (retained.read("y"), retained.read("u")))
    check("y ~ factor(h) cannot refit from the joint release", not retained.fit({"r": "y ~ factor(h)"})["r"].ok)

    # IV with a factor control, next to another factor equation.
    iv_rows = []
    for row, z in zip(rows, (0., 1., 2., 2., 0., 1.), strict=True):
        g = float(row["g"] == "g1")
        d = z + g
        y = 1 + 2 * g + 3 * d
        iv_rows.append({"g": row["g"], "h": row["h"], "z": z, "d": d, "y": y, "u": 2 * y + 1})
    iv = Model({"iv": "y ~ factor(g)+iv(d,z)", "u": "u ~ factor(h)", "s": "y ~ factor(g)+d"},
               columns={"g": None, "h": None, "z": 2., "d": 3., "y": 12., "u": 25.}, factors=factors, max_rows=6,
               response_gram=True)
    ivf = exact(iv, iv_rows)
    check("factor(g) + iv(d, z) = (1, 2, 3)", close(coef(ivf["iv"]), (1., 2., 3.), 1e-10), coef(ivf["iv"]))
    check("structural OLS y ~ factor(g) + d on exact IV data = (1, 2, 3)", close(coef(ivf["s"]), (1., 2., 3.), 1e-10))
    # GAP: the structural residual needs reads of the g indicator.


if __name__ == "__main__":
    sections = [v for k, v in list(globals().items())
                if k.startswith("section_") and v.__module__ == "__main__"]
    for section in sections:
        section()
        print(f"{section.__name__}: ok")
    print(f"g_formula: {python_model.checks} checks passed")
