"""Port of tests/temporal_regression.py (check_lagged_covariance,
check_temporal_regression) onto the one model class.

Lags are formula terms (`lag(x, k)`, `factor(lag(g, k))`); the window sample
comes from the `series` option over declared key columns; raw rows from the
`rows` option; prediction with public history goes through `Fit.predict`
(rows of the same series in one table, NaN where a window is incomplete).
References are numpy on independently aligned rows and the old literals.
"""
import math
from fractions import Fraction

from python_model import *
from opendp.model import Model


def state(e):
    """An equation's fitted numbers, without its name and term labels."""
    return {k: v for k, v in e.raw.items() if k not in ("name", "terms")}


def coef(e, response=0):
    s = e.states[0]
    return [s["intercept"][response], *s["coefficients"][response]]


def id_bounds(d, rows_per_person):
    """d persons change, each holding at most `rows_per_person` rows."""
    return [{"by": ["id"], "num_groups": d, "per_group": rows_per_person, "exclusive": True}]


def same_map(model, scale, bounds, outputs):
    b = model._bounds(bounds)
    gaussian = model.plan() >> dp.m.then_gaussian(scale=scale)
    return model.measurement(scale).map(b).delta(outputs) == gaussian.map(b).delta(outputs)


# D1. check_lagged_covariance: a lagged mixed fit on complete windows equals
#     the same fit on independently aligned rows; panels on the same windows;
#     raw-row panels beside it; factors at two offsets.

SITE0 = 2**54


def lagged_groups():
    groups = []
    for person in range(12):
        xs = [(person*3 + t*t) % 11 - 5 for t in range(6)]
        rows = []
        for t in range(6):
            site = (person+t*(1+person % 3)+t//2) % 3
            y = 1 + 2*xs[t-1] + (site-1)*6 + (person+2*t) % 5 - 2
            rows.append((t, SITE0+site, xs[t], y))
        groups.append(rows[::-1])
    groups[0] = [r for r in groups[0] if r[0] != 2] + [groups[0][-1]]
    groups.append([(0, SITE0, 0, 0), (2, SITE0, 5, 20)])
    return groups


def code(p, t):
    return (p*p+t+t//(1+p % 3)) % 3


def section_lagged_covariance():
    groups = lagged_groups()
    rows = [dict(id=p, slot=t, site=s, x=float(x), y=float(y)) for p, g in enumerate(groups) for t, s, x, y in g]
    aligned, wrong_keys, aligned_people = [], [], []
    for p, group in enumerate(groups):
        people = []
        for t, site, _, y in group:
            prior = [(s, x) for time, s, x, _ in group if time == t-1]
            if len(prior) == 1 and sum(time == t for time, *_ in group) == 1:
                s, x = prior[0]
                aligned.append(dict(id=p, site=site, x=float(x), y=float(y)))
                wrong_keys.append(dict(id=p, site=s, x=float(x), y=float(y)))
                people.append((x, y))
        aligned_people.append(people)
    cols = {"x": 5., "y": 32.}
    timed = dict(columns=cols, keys={"id": "equality", "site": "equality", "slot": "index"}, max_rows=16*6,
                 invariants=[{"by": ["slot"], "key_range": [6]}, {"by": ["id"], "max_length": 6}])
    untimed = dict(columns=cols, keys={"id": "equality", "site": "equality"}, max_rows=16*6,
                   invariants=[{"by": ["id"], "max_length": 5}])
    series = (["id"], "slot")
    cov = "y ~ lag(x,1) + (1 | site)"

    # Old l.41-47: the raw lag-one residual with lagged terms was refused.
    residual = Model({"m": cov}, series=series, residual_lag=True, **timed)
    check("a lag term with the raw lag-one residual is refused (l.41)", raises(residual.plan))

    model = Model({"m": cov}, series=series, **timed)
    reference = Model({"m": "y ~ x + (1 | site)"}, **untimed)
    raw = list(model.plan()(model._pack(rows)))
    check("windowed draw == draw of the reference on aligned rows (l.53)",
          raw == list(reference.plan()(reference._pack(aligned))))
    check("windowed draw != reference on lag-row site keys (l.53)",
          raw != list(reference.plan()(reference._pack(wrong_keys))))
    for d in (0, 1, 2):
        check(f"measurement map = plan then Gaussian, {d} persons (l.56-57)",
              same_map(model, .01, id_bounds(d, 6), [0., 1.]))
    fit = exact(model, rows)
    st, ref_st = fit["m"], exact(reference, aligned)["m"]
    check("windowed fit == aligned reference fit: fixed effects, components, status (l.58,67-68)",
          state(st) == state(ref_st), (st.raw, ref_st.raw))
    check("wrong-key reference has other variance components (l.53)",
          exact(reference, wrong_keys)["m"].covariance["parameters"] != st.covariance["parameters"])
    check("a fit is the refit of its own release (l.61,76)", state(fit.refit(model.equations)["m"]) == state(st))
    params = st.covariance["parameters"]
    check("two components (site, residual): no lag-one component (l.70)", len(params) == 2, params)
    check("site variance component > 0 (l.69)", params[0] > 0, params)
    check("feature name lag(x, 1) (l.71)", st.terms == ["lag(x, 1)"], st.terms)
    # Prediction with public history (l.72): slot 1 history, slot 2 target.
    pred = fit.predict("m", [dict(id=0, slot=1, site=SITE0, x=3., y=0.), dict(id=0, slot=2, site=SITE0, x=0., y=0.)])
    check("predict at slot 2 from x=3 at slot 1 = intercept + 3·b (l.72)",
          math.isnan(pred[0]) and math.isclose(pred[1], st.intercept + 3*st.coefficients["lag(x, 1)"], abs_tol=1e-13),
          pred)
    # Refits from the same draw (l.87-98).
    r = fit.refit({"fixed": "y ~ lag(x, 1)", "same": cov, "lag2": "y ~ lag(x, 2) + (1 | site)",
                   "within": "y ~ lag(x,1) + absorb(id)"})
    A = np.array([(a["x"], a["y"]) for a in aligned])
    ols = np.linalg.lstsq(np.c_[np.ones(len(A)), A[:, 0]], A[:, 1], rcond=None)[0]
    check("refit y ~ lag(x, 1) = OLS on aligned rows (l.89)", close(coef(r["fixed"]), ols, 1e-12), r["fixed"].raw)
    check("refit of the model's own formula = its state (l.90)", state(r["same"]) == state(st))
    check("refit at another lag (another window) fails alone (l.91)", not r["lag2"].ok)
    check("refit of an absorbed panel not in the release fails alone (l.131-136)", not r["within"].ok)

    # Panels on the same complete windows (l.103-137).
    panel = Model({"cov": cov, "pooled": "y ~ lag(x,1)", "within": "y ~ lag(x,1) + absorb(id)",
                   "between": "y ~ lag(x,1) + between(id)"}, series=series, **timed)
    panel_ref = Model({"cov": "y ~ x + (1 | site)", "pooled": "y ~ x", "within": "y ~ x + absorb(id)",
                       "between": "y ~ x + between(id)"}, **untimed)
    check("panel windowed draw == panel draw on aligned rows (l.108-109)",
          list(panel.plan()(panel._pack(rows))) == list(panel_ref.plan()(panel_ref._pack(aligned))))
    check("panel maps equal the aligned panel's maps, d = 0,1,2 (l.110)",
          all(panel.map(id_bounds(d, 6)) == panel_ref.map(id_bounds(d, 5)) for d in (0, 1, 2)),
          [(panel.map(id_bounds(d, 6)), panel_ref.map(id_bounds(d, 5))) for d in (1,)])
    pf = exact(panel, rows)
    check("panel fit is the refit of its release (l.112)",
          all(state(pf[n]) == state(pf.refit(panel.equations)[n]) for n in panel.equations))
    check("covariance fit unchanged inside the panel model (l.113)", state(pf["cov"]) == state(st))
    check("pooled slope = the covariance fit's fixed effects (l.114)",
          pf["pooled"].coefficients["lag(x, 1)"] == st.coefficients["lag(x, 1)"])
    xy = [np.asarray(person, dtype=float) for person in aligned_people if person]
    centered = np.concatenate([q - q.mean(axis=0) for q in xy])
    means = np.concatenate([np.tile(q.mean(axis=0), (len(q), 1)) for q in xy])
    within = np.linalg.lstsq(centered[:, :1], centered[:, 1], rcond=None)[0][0]
    between = np.linalg.lstsq(np.c_[np.ones(len(means)), means[:, 0]], means[:, 1], rcond=None)[0]
    check("windowed within slope = person-centered numpy (l.121, 1e-13)",
          close([pf["within"].coefficients["lag(x, 1)"]], [within], 1e-13), pf["within"].raw)
    check("windowed between = size-weighted person means numpy (l.122, 1e-13)",
          close(coef(pf["between"]), between, 1e-13), pf["between"].raw)
    pc = pf.predict("within", [dict(id=0, slot=1, site=SITE0, x=3., y=0.), dict(id=0, slot=2, site=SITE0, x=0., y=0.),
                               dict(id=1, slot=1, site=SITE0, x=1., y=0.), dict(id=1, slot=2, site=SITE0, x=0., y=0.)])
    check("within predictions differ by 2·b between lag x = 3 and 1 (l.123)",
          math.isclose(pc[1] - pc[3], 2*pf["within"].coefficients["lag(x, 1)"], abs_tol=1e-13), pc)

    # Independent raw-row panels beside the windowed covariance fit (l.139-201).
    raw_eqs = {"pooled": ("y ~ x", {"rows": True}), "within": ("y ~ x + absorb(id)", {"rows": True}),
               "between": ("y ~ x + between(id)", {"rows": True})}
    combo = Model({"cov": cov, **raw_eqs}, series=series, **timed)
    raw_only = Model({k: v[0] for k, v in raw_eqs.items()}, columns=cols, keys={"id": "equality"}, max_rows=16*6,
                     invariants=[{"by": ["id"], "max_length": 6}])
    raw_people = [dict(id=r["id"], x=r["x"], y=r["y"]) for r in rows]
    cf, rf = exact(combo, rows), exact(raw_only, raw_people)
    check("combined model: covariance fit unchanged (l.161)", state(cf["cov"]) == state(st))
    check("combined model: raw panels = a separate raw-row model (l.161)",
          all(state(cf[n]) == state(rf[n]) for n in raw_eqs), [(cf[n].raw, rf[n].raw) for n in raw_eqs])
    check("combined fit is the refit of its release (l.161,189)",
          all(state(cf[n]) == state(cf.refit(combo.equations)[n]) for n in combo.equations))
    P = np.array([(r["id"], r["x"], r["y"]) for r in rows])
    ids = P[:, 0].astype(int)
    cx = P[:, 1] - np.array([P[ids == i, 1].mean() for i in ids])
    cy = P[:, 2] - np.array([P[ids == i, 2].mean() for i in ids])
    check("raw within slope = person-centered numpy on raw rows",
          close([cf["within"].coefficients["x"]], [np.linalg.lstsq(cx[:, None], cy, rcond=None)[0][0]], 1e-12))
    check("raw panels differ from the windowed panels (different samples)",
          cf["within"].coefficients["x"] != pf["within"].coefficients["lag(x, 1)"])
    # The direct-sum map (l.165-172): the combined map is the 2-norm of the
    # two blocks' maps, up to rounding outward.
    alone = Model({k: v for k, v in combo.equations.items() if k != "cov"}, **timed)
    for d in (0, 1, 2):
        q = Fraction(model.map(id_bounds(d, 6))) ** 2 + Fraction(alone.map(id_bounds(d, 6))) ** 2
        radius = Fraction(combo.map(id_bounds(d, 6)))
        check(f"combined map² ≥ sum of block maps², d={d} (l.170)", radius >= 0 and radius ** 2 >= q, (radius, q))
        # Upper side: the 2-norm up to float allowances (relative 1e-12 for
        # d ≥ 1; at d = 0 only the allowances remain).
        check(f"combined map is the 2-norm of the block maps up to allowances, d={d} (l.171-172)",
              radius < 1e-9 if d == 0 else radius ** 2 <= q * (1 + Fraction(1, 10**12)), (float(radius), float(q)))
        check(f"combined measurement map = plan then Gaussian, d={d} (l.174)", same_map(combo, .01, id_bounds(d, 6), [0., 1.]))

    # Factors at two offsets (l.203-261).
    schema = {"levels": ["a", "b", "other"], "reference": "a", "other": "other"}
    labels = ("a", "b", "other")
    fcols = {"x": 5., "y": 32., "g": None}
    factor_model = Model({"m": "y ~ lag(x,1) * factor(lag(g,1)) + factor(g) + (1 | site)",
                          "within": "y ~ lag(x,1) * factor(lag(g,1)) + factor(g) + absorb(id)",
                          "raw_within": ("y ~ x * factor(g) + absorb(id)", {"rows": True})},
                         series=series, **{**timed, "columns": fcols}, factors={"g": schema})
    ordinary = Model({"m": "y ~ x * factor(before) + factor(now) + (1 | site)",
                      "within": "y ~ x * factor(before) + factor(now) + absorb(id)"},
                     columns={"x": 5., "y": 32., "now": None, "before": None}, keys=untimed["keys"],
                     factors={"now": schema, "before": schema}, max_rows=16*5, invariants=untimed["invariants"])
    raw_factor = Model({"raw_within": "y ~ x * factor(g) + absorb(id)"}, columns=fcols, keys={"id": "equality"},
                       factors={"g": schema}, max_rows=16*6, invariants=[{"by": ["id"], "max_length": 6}])
    factored = [dict(r, g=labels[code(r["id"], r["slot"])]) for r in rows]
    manual = []
    for p, group in enumerate(groups):
        for t, s, _, y in group:
            prior = [x for time, _, x, _ in group if time == t-1]
            if len(prior) == 1 and sum(time == t for time, *_ in group) == 1:
                manual.append(dict(id=p, site=s, x=float(prior[0]), y=float(y),
                                   now=labels[code(p, t)], before=labels[code(p, t-1)]))
    ff, of = exact(factor_model, factored), exact(ordinary, manual)
    a, e = ff["m"], of["m"]
    check("factor-lag mixed fit: intercept and components = ordinary fit on aligned rows (l.234)",
          a.intercept == e.intercept and a.covariance == e.covariance and a.status == e.status, (a.raw, e.raw))
    check("factor-lag mixed fit: coefficients = ordinary fit, as sets (l.235, 1e-13)",
          close(sorted(a.states[0]["coefficients"][0]), sorted(e.states[0]["coefficients"][0]), 1e-13))
    check("factor-lag within fit = ordinary within fit on aligned rows (l.242)",
          close(sorted(coef(ff["within"])), sorted(coef(of["within"])), 1e-13), (ff["within"].raw, of["within"].raw))
    check("raw-row factor panel beside the windowed fits = a separate raw-row model (l.251)",
          state(ff["raw_within"]) == state(exact(raw_factor, [dict(id=r["id"], x=r["x"], y=r["y"], g=r["g"]) for r in factored])["raw_within"]))
    check("factor model is the refit of its release (l.243,257)",
          all(state(ff[n]) == state(ff.refit(factor_model.equations)[n]) for n in factor_model.equations))
    pa = ff.predict("m", [dict(id=0, slot=1, site=SITE0, x=3., y=0., g="b"),
                          dict(id=0, slot=2, site=SITE0, x=0., y=0., g="unseen")])
    pe = of.predict("m", [dict(id=0, site=SITE0, x=3., y=0., now="other", before="b")])
    check("factor-lag predict (g unseen → other, lag g = b, lag x = 3) = ordinary predict (l.236-237, 1e-13)",
          math.isnan(pa[0]) and math.isclose(pa[1], pe[0], abs_tol=1e-13), (pa, pe))
    fixed_only = ff.refit({"f": "y ~ lag(x,1) * factor(lag(g,1)) + factor(g)"})["f"]
    fixed_ref = exact(Model({"f": "y ~ x * factor(before) + factor(now)"}, columns=ordinary.columns,
                            keys=ordinary.keys, factors=ordinary.factors, max_rows=16*5,
                            invariants=untimed["invariants"]), manual)["f"]
    check("fixed-only refit from the factor release = ordinary OLS on aligned rows (l.258-261, 1e-12)",
          close(sorted(coef(fixed_only)), sorted(coef(fixed_ref)), 1e-12), (fixed_only.raw, fixed_ref.raw))


# D2. check_temporal_regression.

AR_GROUPS = [[(0, 1), (1, 2), (2, 4), (4, 8)], [(0, 3), (2, 5), (3, 6), (3, 9), (4, 7), (5, 0)],
             [(0, -1), (1, 0), (2, 3), (3, 2)]]
AR_LITERAL = [6, 11, 33, 16, 12, 64, 3, 9, 29, 14, 1, 5, 13, 2, 0, 2, 6, 29, 167, 83, 12, 52]


def ar_model(equations, *, slots=6, max_length=6, **options):
    return Model(equations, columns={"y": 9.}, keys={"id": "equality", "slot": "index"}, max_rows=24,
                 invariants=[{"by": ["slot"], "key_range": [slots]}, {"by": ["id"], "max_length": max_length}],
                 series=(["id"], "slot"), response_gram=True, **options)


def ar_rows(groups):
    return [{"id": p, "slot": t, "y": float(y)} for p, g in enumerate(groups) for t, y in g]


def section_temporal_ar():
    groups = AR_GROUPS
    rows = ar_rows(groups)
    ar1, gap, ar2 = "y ~ lag(y,1)", "y ~ lag(y,2)", "y ~ lag(y,1) + lag(y,2)"
    formulas = {"ar1": ar1, "gap": gap, "ar2": ar2}
    check("no eligible support: lag(y,6) with 6 slots does not compile (l.278, 479)",
          raises(lambda: ar_model({"a": "y ~ lag(y,6)"}).plan()))
    why = message(lambda: ar_model({"a": "y ~ lag(y,6)"}).plan())
    check("the refusal names the lag and the time range", "lag 6 reaches past the time range" in why, why)
    # GAP l.278-284, 478: one row per person leaves no lag-1 window; the old
    # binder refused the plan, the new compiler accepts it.
    check("GAP l.478: ar1 with at most one row per person compiles (old: refused, no eligible support)",
          not raises(lambda: ar_model({"a": ar1}, max_length=1).plan()))
    check("the response as its own predictor is refused (l.481)",
          raises(lambda: ar_model({"a": "y ~ y + lag(y, 1)"}).plan()))
    check("a non-integer lag is a formula error (l.480)", raises(lambda: ar_model({"a": "y ~ lag(y, 1.0)"}).plan()))
    model = ar_model(formulas)
    plan = model.plan()
    draw = lambda rs, m=model: list(m.plan()(m._pack(rs)))
    raw = draw(rows)
    check("draw: the old 22 statistics, as a multiset (l.292)", sorted(raw) == sorted(AR_LITERAL), raw)
    check("draw: the ar1 window block [6,11,33,16,12,64] is one run (l.292)",
          any(raw[i:i+6] == AR_LITERAL[:6] for i in range(len(raw))), raw)
    shuffled = [dict(r, id=2-r["id"]) for r in rows[::-1]]
    check("draw invariant to unit order and row order (l.293)", draw(shuffled) == raw)
    check("draw unchanged with a 10^7-slot range (l.294-295)", draw(rows, ar_model(formulas, slots=10**7)) == raw)
    check("empty table: all-zero draw (l.297)", draw([]) == [0.] * len(raw))
    wide = Model(formulas, columns={"v": 2., "y": 9.}, keys=model.keys, max_rows=24, invariants=model.invariants,
                 series=(["id"], "slot"), response_gram=True)
    check("an unused extra column leaves the draw and the maps unchanged (l.367-426, extra lane)",
          draw([dict(r, v=1.) for r in rows], wide) == raw
          and all(wide.map(id_bounds(d, 6)) == model.map(id_bounds(d, 6)) for d in (0, 1, 2)))
    release = model.release(raw, 0.)
    check("ar1 window mass 6, ar2 window mass 3, Σy = 11, Σy² = 33 on the ar1 window (l.292,356-357)",
          [release.read(*q)[0] for q in (("ar1",), ("ar2",), ("ar1", "y"), ("ar1", "y", "y"))] == [6, 3, 11, 33])
    check("without the first person, ar1 window mass 4 (l.296)",
          model.release(draw([r for r in rows if r["id"] != 0]), 0.).read("ar1")[0] == 4)
    check("a release of the wrong length raises (l.290)", raises(lambda: model.release(raw[:-1], 0.).fit()))
    inf_fit = model.release([math.inf, *raw[1:]], 0.).fit()
    check("a nonfinite coordinate fails only the equations reading it (l.291: old rejected the release)",
          not inf_fit["ar2"].ok and inf_fit["ar1"].ok and inf_fit["gap"].ok, {k: inf_fit[k].ok for k in inf_fit})

    fit = exact(model, rows)
    for name, expected in zip(formulas, [(32/15, -3/20), (64/21, 25/28), (17/4, -3/4, 5/4)]):
        check(f"{name} coefficients {expected} (l.350-352, 1e-14)", close(coef(fit[name]), expected, 1e-14), fit[name].raw)
    check("lag offsets as term names (l.353)",
          [fit[n].terms for n in formulas] == [["lag(y, 1)"], ["lag(y, 2)"], ["lag(y, 1)", "lag(y, 2)"]])
    check("fresh fit = refit of its own release (l.311,329,337,349)",
          all(state(fit[n]) == state(fit.refit(model.equations)[n]) for n in formulas))
    noisy = model.fit(rows, bounds=ROW, scale=.25)
    check("noisy draw differs from the exact draw, scale recorded (l.340)",
          noisy.release.draw != raw and noisy.release.scale == .25)
    check("noisy fit = refit of the same draw (l.337)",
          all(state(noisy[n]) == state(noisy.refit(model.equations)[n]) for n in formulas))
    empty = model.release(draw([]), 0.).fit()
    check("a zero-mass release fails every equation (old: invalid_mass, l.354)",
          all(not empty[n].ok for n in formulas), {n: empty[n].raw for n in formulas})
    for d in range(3):
        check(f"measurement map = plan then Gaussian, d={d} (l.342-343)", same_map(model, .25, id_bounds(d, 6), [0., 1.]))

    # Window vs raw samples with the same terms (l.299-326).
    equations = {"window": "y ~ 1", "lag": ar1, "raw": ("y ~ 1", {"rows": True})}
    sample_model = ar_model(equations)
    sample_raw = draw(rows, sample_model)
    reverse = ar_model(dict(reversed(tuple(equations.items()))))
    check("reversed equation order: same draw (l.309)", draw(rows, reverse) == sample_raw)
    sf = exact(sample_model, rows)
    check("window mean 34/12, AR(1) intercept 32/15, raw mean 49/14 (l.313)",
          close([sf[n].intercept for n in equations], [34/12, 32/15, 49/14], 1e-14))
    rf = reverse.release(sample_raw, 0.).fit()
    check("reversed model fits the same draw to the same states (l.312)",
          all(state(rf[n]) == state(sf[n]) for n in equations))
    raw_only = exact(ar_model({"raw": ("y ~ 1", {"rows": True})}), rows)
    window_only = exact(ar_model({"window": "y ~ 1"}), rows)
    check("raw-sample refit from the shared draw = its own fit (l.318)",
          state(sf.refit({"raw": ("y ~ 1", {"rows": True})})["raw"]) == state(raw_only["raw"]))
    check("window mean cannot be refit from a raw-sample release (l.319)",
          not raw_only.refit({"window": "y ~ 1"})["window"].ok)
    check("raw mean cannot be refit from a window release (l.320)",
          not window_only.refit({"raw": ("y ~ 1", {"rows": True})})["raw"].ok)
    check("a lag term on raw rows (rows=True) is refused (l.321)",
          raises(lambda: ar_model({"a": (ar1, {"rows": True})}).plan()))
    for d in range(3):
        check(f"sample model: measurement map = plan then Gaussian, d={d} (l.322-326)",
              same_map(sample_model, 100., id_bounds(d, 6), [0., 1., 2.]))

    # Reordered and duplicated equations share statistics (l.442-452).
    rev = ar_model({"dup": ar1, "rev": "y ~ lag(y,2) + lag(y,1)", "gap": gap, "ar1": ar1})
    check("duplicate and reordered equations: same draw (l.444)", draw(rows, rev) == raw)
    check("duplicate and reordered equations: same maps (l.445)",
          all(rev.map(id_bounds(d, 6)) == model.map(id_bounds(d, 6)) for d in (0, 1, 2)))
    perturbed = [v + (j+1)/1000 for j, v in enumerate(raw)]
    pn = model.release(perturbed, 1.).fit()
    rn = rev.release(perturbed, 1.).fit()
    check("dup = ar1 on a perturbed draw (l.452)", state(rn["dup"]) == state(rn["ar1"]) == state(pn["ar1"]))
    check("rev = ar2 with its two coefficients swapped (l.442)",
          close(coef(rn["rev"]), np.array(coef(pn["ar2"]))[[0, 2, 1]], 1e-12), (rn["rev"].raw, pn["ar2"].raw))
    # The ar1 refit reads exactly its six statistics (l.453-462).
    single = ar_model({"ar1": ar1})
    single_raw = draw(rows, single)
    start = next(i for i in range(len(raw)) if raw[i:i+6] == single_raw)
    block = perturbed[start:start+6]
    sf1 = single.release(block, 1.).fit()
    check("ar1 refit from the perturbed 3-equation draw = ar1 fit from its own six coordinates (l.461)",
          state(pn["ar1"]) == state(sf1["ar1"]))
    # Closed form from the six statistics, located by their exact values
    # (distinct in the ar1-only draw).
    check("the ar1 block occurs once in the 3-equation draw",
          sum(raw[i:i+6] == single_raw for i in range(len(raw))) == 1 and len(set(single_raw)) == 6)
    by_value = dict(zip(single_raw, block))
    n, sy, sxy, sx, sxx = (by_value[v] for v in (6., 11., 16., 12., 64.))
    slope = (n*sxy-sx*sy)/(n*sxx-sx*sx)
    check("ar1 refit slope = closed form (nΣxy−ΣxΣy)/(nΣx²−(Σx)²) of the perturbed statistics (l.462, 1e-14)",
          abs(pn["ar1"].coefficients["lag(y, 1)"] - slope) < 1e-14, slope)
    check("ar2 cannot be refit from an ar1-only release (l.463)", not sf1.refit({"ar2": ar2})["ar2"].ok)
    tail = ar_model({"gap": gap, "ar2": ar2})
    tf = exact(tail, rows)
    check("gap refit from a gap+ar2 release = gap fit from the full release (l.475)",
          state(tf.refit({"gap": gap})["gap"]) == state(fit["gap"]))
    check("ar1 cannot be refit from a gap+ar2 release (l.476)", not tf.refit({"ar1": ar1})["ar1"].ok)
    check("ar1 cannot be refit from an ar2-only release (l.477)",
          not exact(ar_model({"ar2": ar2}), rows).refit({"ar1": ar1})["ar1"].ok)
    nf = exact(ar_model({"a": ar1 + " - 1"}), rows)["a"]
    check("ar1 - 1: intercept 0 (l.485-486)", nf.intercept == 0, nf.raw)

    # Prediction from public history (l.488-500): one table per target.
    H = lambda t, y, i=0: {"id": i, "slot": t, "y": float(y)}
    history = [H(0, 1), H(3, 6), H(3, 9)]
    preds = [fit.predict("ar1", history + [target])[-1] for target in (H(2, 0), H(1, 0), H(4, 0))]
    check("predict: missing slot 1 → NaN (l.490)", math.isnan(preds[0]), preds)
    check("predict: slot 1 from y=1 at slot 0 = 32/15 − 3/20 (l.490)", math.isclose(preds[1], 32/15-.15, abs_tol=1e-14), preds)
    check("predict: ambiguous history at slot 3 → NaN (l.490)", math.isnan(preds[2]), preds)
    check("predict: same id history gives the same value (l.492)",
          fit.predict("ar1", [H(0, 1, 5), H(1, 0, 5)])[-1] == preds[1])
    check("predict: history of another id does not apply → NaN (l.493; old raised)",
          math.isnan(fit.predict("ar1", [H(0, 1, 5), H(1, 0, 6)])[-1]))
    check("predict without history → NaN (l.500; old raised)", math.isnan(fit.predict("ar1", [H(1, 1)])[0]))
    # Recursive forecasting by host composition (l.496-497); no native option.
    one = fit.predict("ar1", [H(0, 1), H(1, 0)])[-1]
    two = fit.predict("ar1", [H(0, 1), H(1, one), H(2, 0)])[-1]
    check("two-step forecast by feeding back the one-step prediction (l.497)",
          close([two, one], [32/15-.15*(32/15-.15), 32/15-.15], 1e-14), (two, one))
    rec = fit.predict("ar1", [H(0, 1), H(1, 0), H(2, 0), H(3, 0)], forecast=[1, 2, 3])
    three = 32/15 - .15 * two
    check("native recursive forecast (forecast=[1, 2, 3]) = feeding back by hand, three steps",
          close(rec[1:], [one, two, three], 1e-14), rec)
    check("without forecast the later rows read the given responses",
          close(fit.predict("ar1", [H(0, 1), H(1, 0), H(2, 0)])[2], 32/15, 1e-14))

    # Calibration (l.503-509): zCDP ρ = 1/2 needs scale ≥ Δ.
    bounds = id_bounds(1, 6)
    delta = model.map(bounds)
    scale = float(delta)
    if Fraction(scale) < Fraction(delta):
        scale = math.nextafter(scale, math.inf)
    budget = dp.PrivacyBudget(zCDP=(.5, 0.))
    check("scale = Δ (rounded up) passes zCDP ρ = 1/2 (l.508)", model.measurement(scale).check(model._bounds(bounds), budget))
    check("the next smaller float fails (l.509)",
          not model.measurement(math.nextafter(scale, 0.)).check(model._bounds(bounds), budget))
    released = model.fit(rows, bounds=bounds, privacy_loss=("zCDP", 1.))
    check("a calibrated release refits to itself (l.514)",
          all(state(released[n]) == state(released.refit(model.equations)[n]) for n in formulas))
    check("calibrated release refits ar1; lag 3 is not in it (l.523-527)",
          state(released.refit({"ar1": ar1})["ar1"]) == state(released["ar1"])
          and not released.refit({"x": "y ~ lag(y,3)"})["x"].ok)


def iv_data():
    rng = np.random.default_rng(23)
    rows, windows, lag_two_only = [], [], []
    for person in range(20):
        x, u, z = rng.uniform(-1, 1, (3, 8))
        d = 2*z + rng.uniform(-.3, .3, 8)
        y = .7*x + 1.5*np.r_[0, d[:-1]] + rng.uniform(-.2, .2, 8)
        w = 1+x/2
        excluded = person % 8
        occupied = set(range(8))-{excluded, (excluded+4) % 8}
        data = np.array([x, u, z, d, y, w]).T
        unit = [(t, data[t]) for t in range(8) if t != excluded]
        unit.append(((excluded+4) % 8, data[(excluded+4) % 8]))
        for t, values in reversed(unit):
            rows.append({"id": person, "slot": t, **dict(zip("xuzdyw", map(float, values)))})
        windows.extend((data[t], data[t-1], data[t-2]) for t in sorted(occupied)
                       if t-1 in occupied and t-2 in occupied)
        lag_two_only.extend((data[t], data[t-2]) for t in sorted(occupied) if t-2 in occupied)
    return rows, np.array(windows).transpose(1, 0, 2), np.array(lag_two_only).transpose(1, 0, 2)


def section_temporal_designs():
    rows, (now, lag1, lag2), (wls_now, wls_lag) = iv_data()
    shared = dict(columns=dict(x=1., u=1., z=1., d=3., y=5., w=2.), keys={"id": "equality", "slot": "index"},
                  max_rows=160, nonnegative=["w"], series=(["id"], "slot"),
                  invariants=[{"by": ["slot"], "key_range": [8]}, {"by": ["id"], "max_length": 8}])
    # Lagged endogenous columns and instruments (l.559-573): two-stage least
    # squares on the complete windows, against numpy.
    iv = Model({"iv": "y ~ x + iv(lag(d,1), lag(z,1) + lag(z,2))"}, response_gram=True, **shared)
    ivs = exact(iv, rows)["iv"]
    Xs = np.c_[np.ones(len(now)), now[:, 0], lag1[:, 3]]
    Zs = np.c_[np.ones(len(now)), now[:, 0], lag1[:, 2], lag2[:, 2]]
    P = Zs @ np.linalg.pinv(Zs.T @ Zs) @ Zs.T
    tsls = np.linalg.solve(Xs.T @ P @ Xs, Xs.T @ P @ now[:, 4])
    check("iv(lag(d,1), lag(z,1) + lag(z,2)) = numpy 2SLS on the windows (1e-10)",
          close([ivs.intercept, *ivs.coefficients.values()], tsls, 1e-10), (ivs.raw, tsls))
    check("lagged IV terms are named", ivs.terms == ["x", "lag(d, 1)"], ivs.terms)

    # Weighted least squares on the lag-two support, beside an unweighted
    # sibling (l.576-590; the IV sibling is the GAP above).
    weighted = "y ~ x + lag(z,2)"
    named = Model({"wls": weighted, "ols": (weighted, {"weight": None})}, weight="w", **shared)
    fit = exact(named, rows)
    X = np.c_[np.ones(len(wls_now)), wls_now[:, 0], wls_lag[:, 2]]
    sqrt_w = np.sqrt(wls_now[:, 5])
    wls_expected = np.linalg.lstsq(X * sqrt_w[:, None], wls_now[:, 4] * sqrt_w, rcond=None)[0]
    check("WLS sample needs only the lag-two slot (l.586)", len(wls_now) > len(now))
    check("WLS on the lag-two windows = numpy (l.590, 1e-12)", close(coef(fit["wls"]), wls_expected, 1e-12), fit["wls"].raw)
    check("unweighted sibling = numpy OLS on the same windows (1e-12)",
          close(coef(fit["ols"]), np.linalg.lstsq(X, wls_now[:, 4], rcond=None)[0], 1e-12))
    check("WLS fit is the refit of its release (l.582-583)",
          all(state(fit[n]) == state(fit.refit(named.equations)[n]) for n in named.equations))
    r = fit.refit({"reordered": ("y ~ lag(z,2) + x", {"weight": "w"}),
                   "lag3": ("y ~ x + lag(z,3)", {"weight": "w"}),
                   "ridge": (weighted, {"weight": "w", "penalty": {"ridge": 1}})})
    check("reordered WLS refit = permuted coefficients (l.594-600, 1e-12)",
          close(coef(r["reordered"]), wls_expected[[0, 2, 1]], 1e-12), r["reordered"].raw)
    check("a refit at lag 3 (another window) fails alone (l.617)", not r["lag3"].ok)
    W = wls_now[:, 5]
    Xc = X[:, 1:] - (W @ X[:, 1:]) / W.sum()
    yc = wls_now[:, 4] - (W @ wls_now[:, 4]) / W.sum()
    ridge = np.linalg.solve(Xc.T @ (Xc * W[:, None]) + np.eye(2), Xc.T @ (yc * W))
    check("weighted ridge(1) refit = numpy centered weighted ridge (l.614-616, 1e-12)",
          close(r["ridge"].states[0]["coefficients"][0], ridge, 1e-12), r["ridge"].raw)
    # Zero weights fail only the weighted fit (l.603-609).
    zero = exact(named, [dict(q, w=0.) for q in rows])
    check("zero weights: WLS has no state, the unweighted sibling is unchanged (l.607)",
          not zero["wls"].ok and state(zero["ols"]) == state(fit["ols"]))
    check("zero weights: refit of the same draw agrees (l.608-609)",
          not zero.refit(named.equations)["wls"].ok and state(zero.refit(named.equations)["ols"]) == state(fit["ols"]))

    # A factor at a lag on the lag-1/lag-2 windows (l.619-662, without the
    # instrument): OLS of y on x * factor(lag(g,1)) + lag(d,1) + lag(z,2).
    factor_rows = [dict(q, g=("a", "b")[q["slot"] % 2]) for q in rows]
    fopts = dict(shared, columns={**shared["columns"], "g": None})
    factor_model = Model({"f": ("y ~ x * factor(lag(g,1)) + lag(d,1) + lag(z,2)", {"weight": None}), "wls": weighted},
                         weight="w", factors={"g": {"levels": ["a", "b"], "other": "b"}}, **fopts)
    ff = exact(factor_model, factor_rows)
    counts_ok = []
    for person in range(20):
        slots = sorted(q["slot"] for q in rows if q["id"] == person)
        for t in sorted(set(slots)):
            if all(slots.count(t-h) == 1 for h in (0, 1, 2)):
                counts_ok.append((t-1) % 2)
    I = np.array(counts_ok, dtype=float)
    C = np.c_[np.ones(len(now)), now[:, 0], I, now[:, 0]*I, lag1[:, 3], lag2[:, 2]]
    expected = np.linalg.lstsq(C, now[:, 4], rcond=None)[0]
    check("factor(lag(g,1)) on the lag-1/2 windows = numpy OLS (l.643, 1e-12)", close(coef(ff["f"]), expected, 1e-12),
          ff["f"].raw)
    check("factor-lag term names cover x, the lagged indicator and their product (l.642)",
          len(ff["f"].terms) == 5 and ff["f"].terms[0] == "x" and all("lag(" in t for t in ff["f"].terms[1:3]),
          ff["f"].terms)
    check("WLS sibling unchanged by the factor equation (l.644)", close(coef(ff["wls"]), wls_expected, 1e-12))
    pred = ff.predict("f", [dict(id=0, slot=0, x=0., u=0., z=.4, d=0., y=0., w=1., g="a"),
                            dict(id=0, slot=1, x=0., u=0., z=0., d=.3, y=0., w=1., g="unknown"),
                            dict(id=0, slot=2, x=.25, u=0., z=0., d=0., y=0., w=1., g="a")])
    check("factor-lag predict: g unknown → other b at slot 1 (l.657-658, 1e-12)",
          math.isclose(pred[2], np.array([1, .25, 1, .25, .3, .4]) @ expected, abs_tol=1e-12), pred)
    constant = exact(factor_model, [dict(q, g="a") for q in rows])
    check("constant g: WLS sibling unchanged (l.634-635)", state(constant["wls"]) == state(ff["wls"]))
    check("factor model is the refit of its release (l.646)",
          all(state(ff[n]) == state(ff.refit(factor_model.equations)[n]) for n in factor_model.equations))
    check("WLS refit from the factor release = its fit (l.650-652)",
          state(ff.refit({"wls": (weighted, {"weight": "w"})})["wls"]) == state(ff["wls"]))

    # Two responses with a penalty matrix and a lagged interaction (l.664-705).
    penalty = np.diag([.2, .3, .4]); penalty[0, 1] = penalty[1, 0] = .05
    var_formula = "y + u ~ x:lag(y,1) + lag(u,2) + x"
    var = Model({"var": var_formula}, weight="w", penalty={"matrix": penalty.tolist()}, **shared)
    vf = exact(var, rows)
    Xv = np.c_[np.ones(len(now)), now[:, 0]*lag1[:, 4], lag2[:, 1], now[:, 0]]
    Y = now[:, [4, 1]]
    Wv = now[:, 5, None]
    expected = np.linalg.solve(Xv.T @ (Xv*Wv) + np.pad(penalty, ((1, 0), (1, 0))), Xv.T @ (Y*Wv))
    s = vf["var"].states[0]
    check("VAR with a penalty matrix: both responses = numpy (l.701, 1e-12)",
          close(np.c_[s["intercept"], s["coefficients"]].T, expected, 1e-12), s)
    check("VAR term names (l.692)", vf["var"].terms == ["x:lag(y, 1)", "lag(u, 2)", "x"], vf["var"].terms)
    smaller = Model({"s": "y ~ x:lag(y,1) + lag(u,2)"}, weight="w", **shared)
    small = exact(smaller, rows)
    check("smaller design from the VAR release = its own fit (l.677)",
          state(vf.refit({"s": ("y ~ x:lag(y,1) + lag(u,2)", {"penalty": None})})["s"]) == state(small["s"]))
    restricted = "y ~ lag(u,2) + x:lag(y,1) - 1"
    rs_small = small.refit({"r": restricted})["r"]
    rs_full = vf.refit({"r": (restricted, {"penalty": None})})["r"]
    Xi = np.c_[lag2[:, 1], now[:, 0]*lag1[:, 4]]
    sqrt_w = np.sqrt(now[:, 5])
    check("restricted no-intercept refit = numpy WLS (l.689-691, 1e-12)",
          rs_small.intercept == 0 and close(rs_small.states[0]["coefficients"][0],
                                            np.linalg.lstsq(Xi*sqrt_w[:, None], now[:, 4]*sqrt_w, rcond=None)[0], 1e-12),
          rs_small.raw)
    check("restricted refit: same from the smaller and the full release (l.685)", state(rs_small) == state(rs_full))
    check("restricted term names (l.692)", rs_small.terms == ["lag(u, 2)", "x:lag(y, 1)"])
    check("the VAR cannot be refit from the smaller release (l.695)",
          not small.refit({"var": (var_formula, {"penalty": {"matrix": penalty.tolist()}})})["var"].ok)
    pred = vf.predict("var", [dict(id=0, slot=0, x=0., u=.7, z=0., d=0., y=0., w=1.),
                              dict(id=0, slot=1, x=0., u=0., z=0., d=0., y=-.45, w=1.),
                              dict(id=0, slot=2, x=.25, u=0., z=0., d=0., y=0., w=1.)])
    check("VAR predict (first response) from u at slot 0 and y at slot 1 (l.704-705, 1e-12)",
          math.isclose(pred[2], np.array([1, .25*(-.45), .7, .25]) @ expected[:, 0], abs_tol=1e-12), pred)


if __name__ == "__main__":
    import python_model
    for section in (section_lagged_covariance, section_temporal_ar, section_temporal_designs):
        section()
        print(f"{section.__name__}: ok")
    print(f"temporal port: {python_model.checks} checks passed")
