"""Port of tests/python_api.py lines 4199-5485 (grouped/person/covariance
moment fixtures, check_mixed_covariance, check_mixed_panel_union,
check_packed_moment_batch, check_joint_second_moments) onto opendp.model.

Run: OPENDP_LEAN_LIBRARY=build/libopendp.dylib PYTHONPATH=python:tests python3 f_mixed.py
"""
from python_model import *
import python_model as _pm

import math
import struct
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


# Shared helpers ------------------------------------------------------------

def state(fit):
    """The fixed-effect state of a mixed or plain equation fit."""
    return fit.raw.get("state") or fit.raw["states"][0]


def distance(model, a, b):
    """L2 distance between the plan's outputs on two tables."""
    plan = model.plan()
    return float(np.linalg.norm(np.array(plan(model._pack(a))) - np.array(plan(model._pack(b)))))


def ols(X, y):
    return np.linalg.lstsq(X, y, rcond=None)[0]


def cone_least_squares(D, r, blocks, lag, iterations=200000):
    """Independent oracle for the variance-component estimand: minimize
    ||D θ - r|| over θ = (PSD block triangles..., [site variances as 1x1
    blocks], residual[, lag]) with residual >= 0, or residual >= 2|lag| when
    the lag-one component is present. Solved by FISTA in coordinates where the
    cone is (PSD in Frobenius coordinates) x (orthant)."""
    q = D.shape[1]
    # z -> θ: off-diagonals scaled by 1/√2; the residual pair (u, w) gives
    # residual u + w and lag (u - w)/2.
    M = np.zeros((q, q))
    k = 0
    for n in blocks:
        for i in range(n):
            for j in range(i, n):
                M[k, k] = 1. if i == j else 1 / math.sqrt(2)
                k += 1
    if lag:
        M[k, k], M[k, k + 1], M[k + 1, k], M[k + 1, k + 1] = 1., 1., .5, -.5
    else:
        M[k, k] = 1.
    A = D @ M
    L = np.linalg.norm(A, 2) ** 2

    def project(z):
        out = z.copy()
        k = 0
        for n in blocks:
            S = np.zeros((n, n))
            idx = []
            for i in range(n):
                for j in range(i, n):
                    v = z[k] if i == j else z[k] / math.sqrt(2)
                    S[i, j] = S[j, i] = v
                    idx.append((i, j))
                    k += 1
            w, V = np.linalg.eigh(S)
            P = (V * np.maximum(w, 0)) @ V.T
            for t, (i, j) in enumerate(idx):
                out[k - len(idx) + t] = P[i, j] if i == j else P[i, j] * math.sqrt(2)
        out[k:] = np.maximum(out[k:], 0)
        return out

    z = y = np.zeros(q)
    t = 1.
    for _ in range(iterations):
        nxt = project(y - A.T @ (A @ y - r) / L)
        t2 = (1 + math.sqrt(1 + 4 * t * t)) / 2
        y = nxt + (t - 1) / t2 * (nxt - z)
        if np.linalg.norm(nxt - z) <= 1e-15 * max(1., np.linalg.norm(nxt)):
            z = nxt
            break
        z, t = nxt, t2
    return M @ z


# Old fixture: covariance_reference (lines 4531-4551), ported verbatim. It
# enumerates row pairs and returns the 6x4x4 T products of the endpoints
# (1, x, t, y) and the 6x6 D products, for the components (id intercept,
# id intercept x slope, id slope, site, residual, lag one).

def covariance_reference(units):
    rows = [(p, keys[0], keys[1], (1, *[Fraction(f[0]) for f in fields]))
            for p, unit in enumerate(units) for keys, fields in unit]
    people = Counter(row[0] for row in rows)
    sites = Counter(row[1] for row in rows)
    times = Counter((row[0], row[2]) for row in rows)
    pairs = []
    for i, (p, s, slot, wi) in enumerate(rows):
        for j, (q, v, time, wj) in enumerate(rows):
            P, S = int(p == q), int(s == v)
            L = int(P and abs(slot - time) == 1 and times[p, slot] == times[q, time] == 1)
            k = (P, P * (wi[2] + wj[2]), P * wi[2] * wj[2], S, int(i == j), L)
            divisors = (people[p], people[p], people[p], sites[s], 1, 1)
            pairs.append((wi, wj, k, tuple(Fraction(x) / d for x, d in zip(k, divisors, strict=True))))
    t = [sum(wi[l] * q[a] * wj[r] for wi, wj, _, q in pairs)
         for a, l, r in product(range(6), range(4), range(4))]
    d = [sum(q[a] * k[b] for _, _, k, q in pairs) for a, b in product(range(6), repeat=2)]
    return t + d


def cov_row(site, slot, x, t, y):
    return ([site, slot], [[float(x)], [float(t)], [float(y)]])


layouts = [
    [[cov_row(int(s), j, x, j, y)
      for j, (s, x, y) in enumerate(zip(site, [1, 2, 0, 3, 1], [1, -2, 4, 0, 2], strict=True))]
     for site in sites]
    for sites in (("00110", "11001"), ("01001", "10110"))
]
ragged = [
    [cov_row(0, 0, 2, -1, 1), cov_row(1, 1, 1, 0, 2), cov_row(0, 2, 2, 1, 4)],
    [cov_row(0, 0, 0, -1, 3), cov_row(1, 3, 1, 2, 1)],
    [cov_row(1, 2, 1, 1, 2), cov_row(0, 3, 0, 2, -2), cov_row(1, 1, 3, 0, 1)],
]
duplicate = [[cov_row(0, 1, 2, -1, 1), *ragged[0][1:]], *ragged[1:]]
d46, d64, d66, d61, d65, d56 = (96 + 6 * a + b for a, b in [(3, 5), (5, 3), (5, 5), (5, 0), (5, 4), (4, 5)])


def table(units):
    """Old (keys, fields) units as rows of the new table."""
    return [dict(id=p, site=k[0], slot=k[1], x=f[0][0], t=f[1][0], y=f[2][0])
            for p, unit in enumerate(units) for k, f in unit]


COV_COLUMNS = {"x": 3., "t": 4., "y": 4.}
TIMED = dict(keys={"id": "equality", "site": "equality", "slot": "index"}, max_rows=9,
             invariants=[{"by": ["id"], "max_length": 3}, {"by": ["slot"], "key_range": [4]}],
             series=(["id"], "slot"), residual_lag=True)
PLAIN = dict(keys={"id": "equality", "site": "equality"}, max_rows=9,
             invariants=[{"by": ["id"], "max_length": 3}])
PERSON3 = [{"by": ["id"], "num_groups": 1, "per_group": 3, "exclusive": True}]
FORMULA = "y ~ x + t + (1+t | id) + (1 | site)"


# D. The covariance oracle's own properties (lines 4531-4578).

def section_covariance_reference():
    a, b = map(covariance_reference, layouts)
    check("layouts differ only at D[site][lag] and D[lag][site]",
          [i for i, (u, v) in enumerate(zip(a, b, strict=True)) if u != v] == [d46, d64])
    check("D[site][lag] 8/5 vs 4/5, D[lag][site] 8 vs 4",
          (a[d46], b[d46], a[d64], b[d64]) == (Fraction(8, 5), Fraction(4, 5), 8, 4))
    initial = covariance_reference(ragged)
    check("ragged: D[0][3] = 13/3 and D[3][0] = 3", initial[96 + 3] == Fraction(13, 3) and initial[96 + 18] == 3)
    for q in (6, 5):
        D = np.array(initial[96:], dtype=float).reshape(6, 6)[:q, :q]
        check(f"ragged: D has full rank {q}", np.linalg.matrix_rank(D) == q)
    check("D[residual][lag] = D[lag][residual] = 0 (no row is adjacent to itself)",
          initial[96 + 6 * 5 + 4] == 0 and initial[96 + 6 * 4 + 5] == 0)


# E. Mixed covariance fits (check_mixed_covariance, lines 4580-4793).

def section_mixed_covariance():
    datasets = {"ragged": ragged, "ragged[1:]": ragged[1:], "singleton first person": [[ragged[0][0]], *ragged[1:]],
                "duplicate": duplicate}
    for lag, cfg in ((True, TIMED), (False, PLAIN)):
        q = 6 if lag else 5
        model = Model({"m": FORMULA}, columns=COV_COLUMNS, **cfg)
        tag = "lag_one" if lag else "untimed"
        for label, units in datasets.items():
            rows = table(units)
            fit = exact(model, rows)["m"]
            data = np.array([[r["x"], r["t"], r["y"]] for r in rows])
            X = np.c_[np.ones(len(rows)), data[:, :2]]
            beta = ols(X, data[:, 2])
            s = state(fit)
            check(f"{tag}/{label}: fixed effects = OLS on the rows (1e-12)",
                  close([s["intercept"][0], *s["coefficients"][0]], beta, 1e-12), (s, beta))
            residual = data[:, 2] - X @ beta
            check(f"{tag}/{label}: residual cross product = Σ e² (1e-12)",
                  close(fit.diagnostics["residual"], [[residual @ residual]], 1e-12), fit.diagnostics)
            tss = np.sum((data[:, 2] - data[:, 2].mean()) ** 2)
            check(f"{tag}/{label}: R² = 1 - RSS/TSS (1e-12)",
                  close(fit.diagnostics["r_squared"], [1 - residual @ residual / tss], 1e-12))
            check(f"{tag}/{label}: condition number reported", fit.diagnostics["condition"] is not None)
            # Variance components against the oracle's T and D.
            ref = covariance_reference(units)
            T = np.array(ref[:96], dtype=float).reshape(6, 4, 4)[:q]
            D = np.array(ref[96:], dtype=float).reshape(6, 6)[:q, :q]
            c = np.array([-beta[0], -beta[1], -beta[2], 1.])
            r = np.array([c @ T[k] @ c for k in range(q)])
            theta = cone_least_squares(D, r, [2, 1], lag)
            cov = fit.covariance
            check(f"{tag}/{label}: component rank {q}", cov["rank"] == q, cov)
            check(f"{tag}/{label}: components = cone-constrained least squares on the oracle's D, r (1e-6)",
                  cov["parameters"] is not None and close(cov["parameters"], theta, 1e-6), (cov["parameters"], theta))
            check(f"{tag}/{label}: exact release has noise ratio 0", cov["noise_ratio"] == 0)
        rows = table(ragged)
        draw = model.plan()(model._pack(rows))
        base = model.release(draw, 0.).fit()["m"]
        # Noise ratio: linear in the scale on a fixed draw; noise-dominated at 1e6.
        r1, r2, big = (model.release(draw, s).fit()["m"] for s in (1e-6, 2e-6, 1e6))
        check(f"{tag}: noise ratio > 0 and doubles with the scale",
              r1.covariance["noise_ratio"] > 0 and
              math.isclose(r2.covariance["noise_ratio"], 2 * r1.covariance["noise_ratio"], rel_tol=1e-12))
        check(f"{tag}: noise ratio small at scale 1e-6 (< 1e-4); same status as exact",
              r1.covariance["noise_ratio"] < 1e-4 and r1.status == base.status)
        check(f"{tag}: noise_dominated (status 5) at scale 1e6, fixed effects unchanged",
              big.status == 5 and big.states == base.states, big.raw)
        fit = model.release(draw, 0.).fit()
        # Refits from the same draw.
        sub = fit.refit({"s": "y ~ t + (1 | site)"})["s"]
        t = np.array([r["t"] for r in rows]); y = np.array([r["y"] for r in rows])
        check(f"{tag}: refit y ~ t + (1|site): rank 1, slope = OLS",
              sub.rank == 1 and close(state(sub)["coefficients"][0], ols(np.c_[np.ones(len(t)), t], y)[1:], 1e-12))
        check(f"{tag}: refit y ~ t + (1|site) has {3 if lag else 2} components",
              len(sub.covariance["parameters"]) == (3 if lag else 2))
        # Model-level options carry into refits, so the timed refit turns the
        # lag-one residual off explicitly.
        plain_t = ("y ~ t", {"residual_lag": False, "series": None}) if lag else "y ~ t"
        refit_t = fit.refit({"s": plain_t})["s"]
        check(f"{tag}: refit y ~ t has no variance components", refit_t.ok and refit_t.covariance is None, refit_t.raw)
        check(f"{tag}: refit with an unknown key raises",
              raises(lambda: fit.refit({"s": "y ~ x + (1 | unknown)"})))
        # Intercept-only refit = direct fit of that model.
        direct = exact(Model({"i": "y ~ x+t+(1 | id)"}, columns=COV_COLUMNS, **cfg), rows)["i"]
        refit = fit.refit({"i": "y ~ x+t+(1 | id)"})["i"]
        check(f"{tag}: refit y ~ x+t+(1|id) = its direct fit", refit.raw == direct.raw, (refit.raw, direct.raw))
        # Reordered formula: same map, reversed coefficients, same components.
        reorder = Model({"m": "y ~ t+x+(1 | site)+(0+t+1 | id)"}, columns=COV_COLUMNS, **cfg)
        check(f"{tag}: reordered formula has the same map", float(reorder.map(PERSON3)) == float(model.map(PERSON3)))
        swapped = exact(reorder, rows)["m"]
        check(f"{tag}: reordered formula: reversed coefficients",
              close(state(swapped)["coefficients"][0], state(base)["coefficients"][0][::-1], 1e-12) and
              swapped.terms == base.terms[::-1])
        # (1|id) + (0+t|id) compiles; (1+t|id) + (1|id) duplicates the intercept: rank-deficient components.
        split = exact(Model({"m": "y ~ x+t+(1 | id)+(0+t | id)"}, columns=COV_COLUMNS, **cfg), rows)["m"]
        check(f"{tag}: (1|id)+(0+t|id) fits", split.ok and split.covariance["parameters"] is not None)
        dup = exact(Model({"m": "y ~ x+t+(1+t | id)+(1 | id)"}, columns=COV_COLUMNS, **cfg), rows)["m"]
        check(f"{tag}: (1+t|id)+(1|id): component_rank (status 1), no parameters",
              dup.status == 1 and dup.covariance["parameters"] is None, dup.raw)
        # Constant t: the slope block is not identified.
        constant = [dict(r, t=1.) for r in rows]
        joint = Model({"m": "y ~ x+(1+t | id)+(1 | site)", "p": "y ~ x"}, columns=COV_COLUMNS, **cfg)
        cfit = exact(joint, constant)
        check(f"{tag}: constant t: component_rank (status 1)", cfit["m"].status == 1, cfit["m"].raw)
        alone = exact(Model({"p": "y ~ x"}, columns=COV_COLUMNS, **cfg), constant)["p"]
        check(f"{tag}: a failed component fit fails alone: the pooled equation's state is unchanged",
              cfit["p"].states == alone.states)
        # Calibration against the native map.
        budget = dp.PrivacyBudget(zCDP=(1., 0.))
        calibrated = model.fit(rows, bounds=PERSON3, privacy_loss=("zCDP", 1.))
        scale = calibrated.release.scale
        d_in = model._bounds(PERSON3)
        check(f"{tag}: calibrated scale passes", model.measurement(scale).check(d_in, budget))
        check(f"{tag}: calibrated scale is tight (nextafter toward 0 fails)",
              not model.measurement(math.nextafter(scale, 0.)).check(d_in, budget))
        gaussian = model.plan() >> dp.m.then_gaussian(scale=scale)
        check(f"{tag}: measurement map = plan then Gaussian",
              model.measurement(scale).map(d_in).delta([0., 1., 2.]) == gaussian.map(d_in).delta([0., 1., 2.]))
        check(f"{tag}: rho=1e20 fit then refit y ~ x has rank 1",
              model.fit(constant, bounds=PERSON3, privacy_loss=("zCDP", 1e20)).refit({"r": "y ~ x"})["r"].rank == 1)
        # Priority (old pooled_gain): exact fits do not depend on it.
        prior = exact(Model({"m": FORMULA}, columns=COV_COLUMNS, priority=8, **cfg), rows)["m"]
        check(f"{tag}: priority 8: same exact fit", prior.raw == base.raw)
        check(f"{tag}: priority nan / inf refused",
              all(raises(lambda g=g: Model({"m": FORMULA}, columns=COV_COLUMNS, priority=g, **cfg).plan())
                  for g in (math.nan, math.inf)))

    # Keys are exact 64-bit words: a nested key on 2**53, 2**53 + 1 is not merged.
    nested = Model({"m": "y ~ x+t+(1 | site:team)"}, columns=COV_COLUMNS,
                   keys={"id": "equality", "site": "equality", "team": "equality"}, max_rows=9,
                   invariants=[{"by": ["id"], "max_length": 3}])
    wide = [dict(id=0, site=2**53, team=-1, x=0., t=1., y=1.), dict(id=0, site=2**53, team=2, x=1., t=2., y=2.),
            dict(id=1, site=2**53 + 1, team=-1, x=1., t=3., y=3.), dict(id=2, site=2**53, team=-1, x=1., t=0., y=3.)]
    small = [dict(r, site=r["site"] - 2**53, team={-1: 0, 2: 1}[r["team"]]) for r in wide]
    merged = [dict(r, site=0) for r in small]
    a, b, c = (exact(nested, rs)["m"].raw for rs in (wide, small, merged))
    check("nested key on 2**53 / 2**53+1 and -1 = the fit with small keys", a == b, (a, b))
    check("... and differs from the fit with the sites merged", a != c)
    # Factor columns with a priority give the same exact fit.
    g = [{**r, "g": "AB"[i % 2]} for i, r in enumerate(table(ragged))]
    mapped = [exact(Model({"m": "y ~ x+t+factor(g)+(1+t | id)+(1 | site)"}, columns={**COV_COLUMNS, "g": None},
                          factors={"g": {"levels": ["A", "B"], "reference": "A", "other": "B"}},
                          priority=p, **PLAIN), g)["m"].raw for p in (1, 8)]
    check("factor model: priority 1 and 8 give the same exact fit", mapped[0] == mapped[1])


# F. One release for mixed, pooled, within and between (check_mixed_panel_union,
#    lines 4796-4893).

PANEL_POINTS = [(0., 0., 0), (1., 1., 1), (2., 4., 1), (4., 16., 0)]
PANEL_EQUATIONS = {"mixed": "y ~ x + (1 | site)", "pooled": "y ~ x",
                   "within": "y ~ x + absorb(id)", "between": "y ~ x + between(id)"}


def panel_model(equations=PANEL_EQUATIONS):
    return Model(equations, columns={"x": 4., "y": 16.}, keys={"id": "equality", "site": "equality"},
                 max_rows=6, invariants=[{"by": ["id"], "max_length": 2}])


def panel_rows(people, ids=None, sites=None):
    ids = ids or list(range(len(people)))
    return [dict(id=ids[p], site=(sites or {0: 0, 1: 1})[PANEL_POINTS[i][2]], x=PANEL_POINTS[i][0],
                 y=PANEL_POINTS[i][1]) for p, idx in enumerate(people) for i in idx]


def random_intercept_reference(rows, key, residual):
    """(group, residual) components of one random intercept by pair
    enumeration: D[a][b] = Σ_pairs k_a/n_a · k_b, r_a = Σ_pairs k_a/n_a e_i e_j."""
    sizes = Counter(r[key] for r in rows)
    D, rr = np.zeros((2, 2)), np.zeros(2)
    for i, a in enumerate(rows):
        for j, b in enumerate(rows):
            k = (float(a[key] == b[key]), float(i == j))
            qv = (k[0] / sizes[a[key]], k[1])
            D += np.outer(qv, k)
            rr += np.array(qv) * residual[i] * residual[j]
    return np.linalg.solve(D, rr)


def section_panel_union():
    model = panel_model()
    B = [{"by": ["id"], "num_groups": 1, "per_group": 2, "exclusive": True}]
    arrangements = ([[0, 1], [2, 3]], [[0, 2], [1, 3]])
    expected = (((5., 19 / 5)), ((53 / 13, 13 / 3)))
    fits = []
    for people, (within, between) in zip(arrangements, expected):
        rows = panel_rows(people)
        fit = exact(model, rows)
        fits.append(fit)
        check(f"panel {people}: within slope {within}", math.isclose(fit["within"].coefficients["x"], within, abs_tol=1e-14),
              fit["within"])
        check(f"panel {people}: between slope {between}",
              math.isclose(fit["between"].coefficients["x"], between, abs_tol=1e-14), fit["between"])
        check(f"panel {people}: mixed fixed effects = pooled", fit["mixed"].states == fit["pooled"].states)
        x = np.array([r["x"] for r in rows]); y = np.array([r["y"] for r in rows])
        beta = ols(np.c_[np.ones(4), x], y)
        check(f"panel {people}: pooled = OLS (slope 29/7)", close([fit["pooled"].intercept, fit["pooled"].coefficients["x"]],
                                                                   beta, 1e-12) and math.isclose(beta[1], 29 / 7))
        theta = random_intercept_reference(rows, "site", y - np.c_[np.ones(4), x] @ beta)
        cov = fit["mixed"].covariance
        check(f"panel {people}: site and residual components = 2x2 moment solve (interior)",
              fit["mixed"].status == 4 and close(cov["parameters"], theta, 1e-12), (cov, theta))
        check(f"panel {people}: site components only (2 parameters)", len(cov["parameters"]) == 2)
        for name, eq in PANEL_EQUATIONS.items():
            alone = exact(panel_model({name: eq}), rows)[name]
            check(f"panel {people}: {name} in the joint release = its separate fit", alone.raw == fit[name].raw)
        # A fit is the refit of its own release.
        check(f"panel {people}: refit of the model on its draw = the fit",
              all(fit.refit(PANEL_EQUATIONS)[n].raw == fit[n].raw for n in PANEL_EQUATIONS))
    check("panel: the site fit does not depend on the person arrangement", fits[0]["mixed"].raw == fits[1]["mixed"].raw)
    # The joint plan adds only the person products to the site plan's columns.
    rows = panel_rows(arrangements[0])
    site = panel_model({"mixed": PANEL_EQUATIONS["mixed"]})
    joint_size, site_size = (len(m.plan()(m._pack(rows))) for m in (model, site))
    check("panel: the site plan has 10 columns; the joint plan adds at most 3 (person products)",
          site_size == 10 and site_size < joint_size <= site_size + 3, (site_size, joint_size))
    # Exact keys: interleaved ids 2**53, 2**53+1 give the same draw as ids 0, 1.
    lo, hi = 2**53, 2**53 + 1
    frame = [dict(id=i, site=s, x=x, y=y) for i, s, x, y in
             zip([lo, hi, lo, hi], [lo, hi, hi, lo], [0., 2., 1., 4.], [0., 4., 1., 16.])]
    check("panel: interleaved 2**53 / 2**53+1 ids and sites = the draw with keys 0 / 1",
          model.plan()(model._pack(frame)) == model.plan()(model._pack(rows)))
    extreme = [dict(r, id=-2**63 if r["id"] == lo else 2**63 - 1) for r in frame]
    check("panel: ids -2**63 and 2**63-1 = the draw with keys 0 / 1",
          model.plan()(model._pack(extreme)) == model.plan()(model._pack(rows)))
    check("panel: the draw does not depend on row order",
          model.plan()(model._pack(rows[::-1])) == model.plan()(model._pack(rows)))
    # Calibration.
    budget = dp.PrivacyBudget(zCDP=(1., 0.))
    d_in = model._bounds(B)
    scale = model.fit(rows, bounds=B, privacy_loss=("zCDP", 1.)).release.scale
    check("panel: calibrated scale passes and is tight",
          model.measurement(scale).check(d_in, budget) and
          not model.measurement(math.nextafter(scale, 0.)).check(d_in, budget))
    gaussian = model.plan() >> dp.m.then_gaussian(scale=scale)
    check("panel: measurement map = plan then Gaussian at num_groups 1 and 2",
          all(model.measurement(scale).map(model._bounds([{"by": ["id"], "num_groups": n, "per_group": 2,
                                                           "exclusive": True}])).delta([0., 1., 2.]) ==
              gaussian.map(model._bounds([{"by": ["id"], "num_groups": n, "per_group": 2,
                                           "exclusive": True}])).delta([0., 1., 2.]) for n in (1, 2)))
    noisy = model.fit(rows, bounds=B, privacy_loss=("zCDP", 1e30))
    check("panel: rho=1e30 fit then refit = the fit",
          all(noisy.refit(PANEL_EQUATIONS)[n].raw == noisy[n].raw for n in PANEL_EQUATIONS))


# G. Grouped and person products through the model (the top-level fixtures,
#    lines 4199-4513; the person_reference oracle).

def person_reference(units):
    """Old oracle (lines 4420-4450), ported verbatim."""
    sites = defaultdict(list)
    raw, effects = [0, 0], [Fraction(0), Fraction(0)]
    lag, w, b = [0] * 6, [0] * 4, [0] * 4
    for person in units:
        buckets, xs = defaultdict(list), []
        for (g, t), (x, y) in person:
            x, y = tuple(map(Fraction, x)), tuple(map(Fraction, y))
            sites[g].append(x[0])
            xs.append(x[0] ** 2)
            buckets[t].append((x, y))
        raw[0] += len(xs)
        raw[1] += sum(xs)
        if xs:
            effects[0] += sum(xs) ** 2 / len(xs)
        slots = {t: rows[0] for t, rows in buckets.items() if len(rows) == 1}
        if 0 in slots and 1 in slots:
            lag = [z + a * c for z, (a, c) in zip(lag, product(slots[0][0], slots[1][1]), strict=True)]
        occupied = [x for x, _ in slots.values()]
        if occupied:
            mu = [sum(x[j] for x in occupied) / len(occupied) for j in range(2)]
            for i, j in product(range(2), repeat=2):
                w[2 * i + j] += sum((x[i] - mu[i]) * (x[j] - mu[j]) for x in occupied)
                b[2 * i + j] += len(occupied) * mu[i] * mu[j]
    effects[1] = sum(sum(xs) ** 2 / len(xs) for xs in sites.values())
    return {"raw": raw, "effects": effects, "lag": lag, "within": w, "between": b,
            "reverse": [lag[3 * i + j] for j in range(3) for i in range(2)], "repeat": [*lag, raw[0]],
            "alias": raw[:1], "total": [a + c for a, c in zip(w, b, strict=True)]}


people = [
    [([0, 0], [[1., 2.], [0., 0., 0.]]), ([1, 1], [[0., 0.], [3., 4., 5.]])],
    [([0, 0], [[2., 0.], [0., 0., 0.]]), ([0, 0], [[1., 0.], [0., 0., 0.]]),
     ([1, 1], [[3., 0.], [0., 0., 0.]])],
]


def section_person_products():
    check("person_reference literals", person_reference(people) == {
        "raw": [5, 15], "effects": [Fraction(1, 2) + Fraction(196, 3), Fraction(59, 6)],
        "lag": [3, 4, 5, 6, 8, 10], "reverse": [3, 6, 4, 8, 5, 10], "repeat": [3, 4, 5, 6, 8, 10, 5],
        "within": [Fraction(1, 2), 1, 1, 2], "between": [Fraction(19, 2), 1, 1, 2],
        "total": [10, 2, 2, 4], "alias": [5]})
    check("person_reference: site effects of person 0 alone = 1", person_reference(people[:1])["effects"][1] == 1)
    check("person_reference: site effects of person 1 alone = 27/2",
          person_reference(people[1:])["effects"][1] == Fraction(27, 2))
    # The table: person, site (key 0), slot (key 1), x0 x1, y0 y1 y2.
    cols = {"x0": 4., "x1": 4., "y0": 8., "y1": 8., "y2": 8.}
    keys = {"id": "equality", "site": "equality", "slot": "index"}
    inv = [{"by": ["id"], "max_length": 3}, {"by": ["slot"], "key_range": [2]}]

    def rows_of(units):
        return [dict(id=p, site=k[0], slot=k[1], x0=f[0][0], x1=f[0][1], y0=f[1][0], y1=f[1][1], y2=f[1][2])
                for p, u in enumerate(units) for k, f in u]

    raw = Model({"r": ("y0 ~ x0", {"response_gram": True})}, columns=cols, keys=keys, max_rows=6, invariants=inv)
    for units in (people, people[:1], people[1:], [p[::-1] for p in people[::-1]]):
        ref = person_reference(units)
        fit = exact(raw, rows_of(units))
        check(f"raw count and Σ x0² ({ref['raw']})",
              [fit.release.read("r")[0], fit.release.read("r", "x0", "x0")[0]] == list(map(float, ref["raw"])))
    # Within and between on rows unique at their slot (a series without lags):
    # person 1's two slot-0 rows are excluded.
    unique = Model({"w": "x1 ~ x0 + absorb(id)", "b": "x1 ~ x0 + between(id)", "p": "x1 ~ x0"},
                   columns=cols, keys=keys, max_rows=9, invariants=inv, series=(["id"], "slot"))
    alt = [[([0, 0], [[1., 2.], [0., 0., 0.]]), ([0, 1], [[0., 1.], [0., 0., 0.]])],
           [([0, 0], [[2., 0.], [0., 0., 0.]]), ([0, 0], [[1., 0.], [0., 0., 0.]]),
            ([0, 1], [[3., -1.], [0., 0., 0.]])],
           [([1, 0], [[-1., 3.], [0., 0., 0.]]), ([1, 1], [[2., 2.], [0., 0., 0.]])]]
    fit = exact(unique, rows_of(alt))
    kept = [(p, f[0]) for p, u in enumerate(alt) for k, f in u
            if sum(kk[1] == k[1] for kk, _ in u) == 1]
    ids = np.array([p for p, _ in kept]); X = np.array([x for _, x in kept])
    demeaned = X.copy()
    means = {p: X[ids == p].mean(axis=0) for p in set(ids)}
    for i, p in enumerate(ids):
        demeaned[i] -= means[p]
    within = (demeaned[:, 0] @ demeaned[:, 1]) / (demeaned[:, 0] @ demeaned[:, 0])
    check("unique-slot within slope = demeaned OLS on occupied rows",
          math.isclose(fit["w"].coefficients["x0"], within, abs_tol=1e-13), (fit["w"], within))
    G = np.array([means[p] for p in sorted(means)]); n = np.array([(ids == p).sum() for p in sorted(means)])
    Xb = np.c_[np.ones(len(G)), G[:, 0]] * np.sqrt(n)[:, None]
    between = ols(Xb, G[:, 1] * np.sqrt(n))
    check("unique-slot between = size-weighted OLS on person means",
          close([fit["b"].intercept, fit["b"].coefficients["x0"]], between, 1e-13), (fit["b"], between))
    pooled = ols(np.c_[np.ones(len(X)), X[:, 0]], X[:, 1])
    check("unique-slot pooled = OLS on occupied rows only",
          close([fit["p"].intercept, fit["p"].coefficients["x0"]], pooled, 1e-13))
    # Forward lag on unique slots (old forward_fixtures, lines 5160-5186):
    # slots [0,1,3] give x1·x0 = 3/8, [0,1,1] none, [0,2,3] give -1/4; the
    # no-intercept AR(1) slope pools Σ x_t x_{t-1} / Σ x_{t-1}² = (1/8)/(1/2).
    fixtures = [[(0, .5), (1, .75), (3, -1.)], [(0, .5), (1, .75), (1, -.5)], [(0, .5), (2, .5), (3, -.5)]]
    lag = Model({"ar": "x ~ 0 + lag(x, 1)"}, columns={"x": 1.}, keys={"id": "equality", "slot": "index"},
                max_rows=9, invariants=[{"by": ["id"], "max_length": 3}, {"by": ["slot"], "key_range": [4]}],
                series=(["id"], "slot"))
    for units, slope in (([0], 1.5), ([2], -1.), ([0, 1, 2], .25)):
        rows = [dict(id=p, slot=t, x=x) for p in units for t, x in fixtures[p]]
        got = exact(lag, rows)["ar"]
        check(f"AR(1) on unique-slot windows of fixtures {units}: slope {slope}",
              got.ok and math.isclose(got.coefficients["lag(x, 1)"], slope, abs_tol=1e-14), got)
    got = exact(lag, [dict(id=1, slot=t, x=x) for t, x in fixtures[1]])["ar"]
    check("AR(1): a duplicated slot leaves no window (no state)", not got.ok or not got.states or got.rank == 0, got.raw)
    # Soundness of the map on shared keys: an inserted person can move a
    # shared site bucket by more than one row's share (old lines 4321-4327:
    # 9 → 3 under insertion). The plan's change never exceeds its map.
    shared = Model({"m": "y ~ x + (1 | site)"}, columns={"x": 1., "y": 1.}, keys={"id": "equality", "site": "equality"},
                   max_rows=12, invariants=[{"by": ["id"], "max_length": 3}])
    pos = [dict(id=p, site=7, x=1., y=1.) for p in range(3) for _ in range(3)]
    neg = [dict(id=3, site=7, x=-1., y=-1.)] * 3
    bound = float(shared.map(PERSON3))
    moved = distance(shared, pos, pos + neg)
    check("shared site bucket: insertion moves the plan, within its map", 0 < moved <= bound, (moved, bound))
    for drop in range(3):
        sub = [r for r in pos if r["id"] != drop]
        check(f"shared site bucket: removing person {drop} stays within the map", distance(shared, pos, sub) <= bound)


# H. Packed rows: exact sums, edge floats and keys (check_packed_moment_batch,
#    lines 4896-5137).

def section_packed_rows():
    xys = ((0., 0.), (1., 1.), (2., 4.), (4., 16.))
    for fixed in (False, True):
        model = Model({"m": "y ~ x"}, columns={"x": 4., "y": 16.}, max_rows=4, fixed=fixed, response_gram=True)
        for order in ((0, 1, 2, 3), (0, 2, 1, 3)):
            rows = [dict(x=xys[i][0], y=xys[i][1]) for i in order]
            fit = exact(model, rows)
            sums = [fit.release.read("m", *p)[0] for p in [("x",), ("y",), ("x", "x"), ("x", "y"), ("y", "y")]]
            check(f"fixed={fixed} order={order}: Σx, Σy, Σx², Σxy, Σy² = 7, 21, 21, 73, 273", sums == [7, 21, 21, 73, 273])
            check(f"fixed={fixed}: count 4", fit.release.read("m")[0] == 4)
            check(f"fixed={fixed}: y ~ 1 refit intercept = 21/4 exactly",
                  fit.refit({"i": ("y ~ 1", {"response_gram": True})})["i"].intercept == 21 / 4)
            x = np.array([r["x"] for r in rows]); y = np.array([r["y"] for r in rows])
            check(f"fixed={fixed}: y ~ x = OLS (slope 29/7)",
                  close([fit["m"].intercept, fit["m"].coefficients["x"]], ols(np.c_[np.ones(4), x], y), 1e-12))
        if fixed:
            noisy = model.release([v + 1. for v in fit.release.draw], 1.)
            check("a fixed-size table's count is public: read 4 with no variance (old 5115)",
                  noisy.read("m") == (4., 0.), noisy.read("m"))
    model = Model({"m": "y ~ x"}, columns={"x": 4., "y": 16.}, max_rows=6, response_gram=True)
    empty = exact(model, [])
    check("empty table: every read 0", all(empty.release.read("m", *p)[0] == 0 for p in [(), ("x",), ("x", "y")]))
    edge = exact(model, [dict(x=-0., y=1.), dict(x=2.**-1074, y=1.)])
    check("subnormal survives: Σx = Σxy = 2**-1074 exactly",
          edge.release.read("m", "x")[0] == 2.**-1074 and edge.release.read("m", "x", "y")[0] == 2.**-1074)
    clamped = exact(model, [dict(x=5., y=-20.), dict(x=-9., y=3.)]).release
    check("out-of-bound values are clamped when packing: Σx = 4 - 4, Σy = -16 + 3",
          clamped.read("m", "x")[0] == 0. and clamped.read("m", "y")[0] == -13.)
    check("a NaN is refused, not clamped", raises(lambda: exact(model, [dict(x=float("nan"), y=1.)])))
    check("an infinity is refused, not clamped", raises(lambda: exact(model, [dict(x=math.inf, y=1.)])))
    check("membership still rejects out-of-bound rows", not model.space.member([[[5.], [1.]]]))
    check("membership accepts in-bound rows", model.space.member([[[4.], [1.]]]))
    positive = Model({"m": "y ~ x"}, columns={"x": 4., "y": 16.}, nonnegative=["x"], max_rows=2)
    check("a nonnegative column clamps to [0, bound]",
          exact(positive, [dict(x=-3., y=1.), dict(x=7., y=1.)]).release.read("m", "x")[0] == 4.)
    # Eight x columns and two responses with cancellation across the sum tree.
    cols = {**{f"x{i}": 2.**55 for i in range(8)}, "y": 2., "z": 2.}
    wide = Model({"m": "y + z ~ " + " + ".join(f"x{i}" for i in range(8))}, columns=cols, max_rows=9)
    lanes = [[a, 1., -0., 2.**-1074, 1., -1., .5, -.5, .5, -.5] for a in (2.**53, 1., -2.**53, 1., .25, -.5, 0., 1., -1.)]
    for records in (lanes, lanes[::-1]):
        rows = [dict(zip(cols, r)) for r in records]
        fit = exact(wide, rows)
        for p in [("x0",), ("x0", "x0"), ("x0", "x1"), ("x0", "y"), ("x3",), ("x3", "x3"), ("y", "x5")]:
            idx = [list(cols).index(c) for c in p]
            want = sum((math.prod(Fraction(r[i]) for i in idx) for r in records), Fraction())
            got = fit.release.read("m", *p)[0]
            check(f"wide: Σ{'·'.join(p)} = correctly rounded exact sum {float(want)!r}", got == float(want), (got, want))
        check("wide: the response sums are exact (±4.5)",
              fit.release.read("m", "y")[0] == 4.5 and fit.release.read("m", "z")[0] == -4.5)
    check("wide: empty table fits", exact(wide, []).release.read("m")[0] == 0)


# I. Joint second moments: compact maps and the fit from one noisy draw
#    (check_joint_second_moments, lines 5346-5483).

def section_joint_second_moments():
    for q in (3, 4, 17):
        names = ["y", *(f"x{i}" for i in range(1, q))]
        formula = "y ~ " + " + ".join(names[1:])
        for fixed in (True, False):
            model = Model({"m": (formula, {"penalty": {"ridge": 1}})}, columns=dict.fromkeys(names, 1.),
                          max_rows=2 if fixed else 10**8, fixed=fixed, response_gram=True)
            a = dict.fromkeys(names, 1.)
            b = {n: (-1. if i < (q + 1) // 2 else 1.) for i, n in enumerate(names)}
            if fixed:
                expected = 4 * ((q + 1) ** 2 // 4)
                zero = model.map([{"per_group": 0}])
                bound = float(model.map([{"per_group": 2}]))
                check(f"q={q} fixed: map(per_group 1) = map(per_group 0) (an odd change is impossible)",
                      model.map([{"per_group": 1}]) == zero)
                check(f"q={q} fixed: map(2) - map(0) = √(4⌊(q+1)²/4⌋) = √{expected} (rel 1e-15)",
                      math.isclose(float(model.map([{"per_group": 2}]) - zero), math.sqrt(expected), rel_tol=1e-15),
                      (bound, float(zero), math.sqrt(expected)))
                moved = distance(model, [a, a], [a, b])
                check(f"q={q} fixed: the change [a,a]→[a,b] is within the map", moved <= bound * (1 + 1e-15), (moved, bound))
                continue
            radius = math.sqrt((q + 1) * (q + 2) / 2)
            bound = float(model.map([{"per_group": 1}]))
            zero = model.map([{"per_group": 0}])
            check(f"q={q} free: map(1) - map(0) = √((q+1)(q+2)/2) = {radius:.6f} (rel 1e-15)",
                  math.isclose(float(model.map([{"per_group": 1}]) - zero), radius, rel_tol=1e-15),
                  (bound, float(zero), radius))
            check(f"q={q} free: adding the all-ones row moves the plan by at most the map",
                  distance(model, [], [a]) <= bound * (1 + 1e-15))
            if q == 3:
                worst = max(distance(model, [], [dict(zip(names, c))]) for c in product((0., 1., -1.), repeat=q))
                check("q=3 free: every corner row moves the plan by at most the map", worst <= bound * (1 + 1e-15))
                # One noisy draw: full and projected ridge fits equal the
                # numpy solve on the released reads.
                rows = [dict(zip(names, z)) for z in product((-.75, .75), repeat=q)]
                sigma = 1 / 64
                fit = model.fit(rows, bounds=[{"per_group": 1}], scale=sigma)
                read = lambda *p: fit.release.read("m", *p)[0]
                m, sx1, sx2, sy = read(), read("x1"), read("x2"), read("y")
                gram = np.array([[m, sx1, sx2], [sx1, read("x1", "x1") + 1, read("x1", "x2")],
                                 [sx2, read("x1", "x2"), read("x2", "x2") + 1]])
                rhs = np.array([sy, read("x1", "y"), read("x2", "y")])
                s = fit["m"]
                check("q=3 noisy: ridge fit = numpy solve on the released reads (2e-12)",
                      close([s.intercept, *s.coefficients.values()], np.linalg.solve(gram, rhs), 2e-12))
                sub = fit.refit({"s": ("y ~ x1", {"penalty": {"ridge": 1}})})["s"]
                check("q=3 noisy: projected y ~ x1 = numpy solve on the same reads (2e-12)",
                      close([sub.intercept, sub.coefficients["x1"]], np.linalg.solve(gram[:2, :2], rhs[:2]), 2e-12))
                check("q=3 noisy: read variance of the mass scales with σ²",
                      math.isclose(model.fit(rows, bounds=ROW, scale=2 * sigma).release.read("m")[1],
                                   4 * fit.release.read("m")[1], rel_tol=1e-12) and fit.release.read("m")[1] > 0)


SECTIONS = (section_covariance_reference, section_mixed_covariance, section_panel_union,
            section_person_products, section_packed_rows, section_joint_second_moments)

if __name__ == "__main__":
    for section in SECTIONS:
        section()
        print(f"{section.__name__}: ok")
    print(f"f_mixed: {_pm.checks} checks passed")
