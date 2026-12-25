"""Residual correlation, measurement error me(), and sigma ~ g
(experiments/improvements.md, batch F3)."""
import numpy as np

from python_model import *
from opendp.model import Model


RNG = np.random.default_rng(11)
N = 60
LATENT = RNG.uniform(-2, 2, N)
SX = np.round(RNG.uniform(.2, .6, N), 2)
XOBS = np.clip(LATENT + SX * RNG.standard_normal(N), -4, 4)
Z = RNG.uniform(-1, 1, N)
Y = 1 + 2 * LATENT - Z + .3 * RNG.standard_normal(N)
G = np.where(np.arange(N) % 3 == 0, "A", np.where(np.arange(N) % 3 == 1, "B", "C"))
Y2 = np.clip(-1 + LATENT + Z + np.where(G == "A", .1, np.where(G == "B", .5, 1.5)) * RNG.standard_normal(N), -9, 9)
ROWS = [dict(x=float(a), sx=float(b), z=float(c), y=float(d), y2=float(e), g=str(f))
        for a, b, c, d, e, f in zip(XOBS, SX, Z, Y, Y2, G)]
COLUMNS = {"x": 4., "sx": 1., "z": 1., "y": 12., "y2": 9., "g": None}
FACTORS = {"g": {"levels": ["A", "B", "C"]}}


def model(equations):
    return Model(equations, columns=COLUMNS, factors=FACTORS, max_rows=N)


def coef(f):
    return np.array([f.intercept, *f.coefficients.values()])


def design(*cols):
    return np.c_[np.ones(N), np.column_stack(cols)]


def latent(k, p, r):
    """Σ x^k s^p r for the latent x, from the observed moments (Gaussian error of sd s)."""
    from math import comb
    total = np.sum(XOBS ** k * SX ** p * r)
    for j in range(2, k + 1, 2):
        total -= comb(k, j) * np.prod(np.arange(j - 1, 0, -2)) * latent(k - j, p + j, r)
    return total


def section_rescor():
    f = exact(model({"m": ("y + y2 ~ x + z", {"response_gram": True})}), ROWS)["m"]
    X = design(XOBS, Z)
    R = np.c_[Y, Y2] - X @ np.linalg.lstsq(X, np.c_[Y, Y2], rcond=None)[0]
    ref = np.corrcoef(R.T)
    got = f.raw["diagnostics"]["residual_correlation"]
    check("residual correlation of y and y2 = corrcoef of the OLS residuals", close(got, ref, 1e-9), (got, ref))
    one = exact(model({"m": ("y ~ x", {"response_gram": True})}), ROWS)["m"]
    check("one response: residual correlation [[1]]", close(one.raw["diagnostics"]["residual_correlation"], [[1.]]))


def section_me():
    # The method-of-moments correction: E[x_obs²] = E[x²] + E[s²] (independent Gaussian error)
    f = exact(model({"m": "y ~ me(x, sx) + z"}), ROWS)["m"]
    X = design(XOBS, Z)
    A = X.T @ X
    A[1, 1] -= np.sum(SX ** 2)
    ref = np.linalg.solve(A, X.T @ Y)
    check("me(x, sx): the Gram's x² less Σ sx²", f.ok and close(coef(f), ref, 1e-8), (f.raw, ref))
    naive = np.linalg.lstsq(X, Y, rcond=None)[0]
    check("me() undoes attenuation: the slope moves toward 2", abs(coef(f)[1] - 2) < abs(naive[1] - 2), (coef(f), naive))
    check("me(x, sx) is named x", list(f.coefficients) == ["x", "z"], list(f.coefficients))
    c = exact(model({"m": "y ~ me(x, 0.4) + z"}), ROWS)["m"]
    A = X.T @ X
    A[1, 1] -= N * .16
    check("me(x, 0.4): a public constant sd", close(coef(c), np.linalg.solve(A, X.T @ Y), 1e-8))
    # x twice or more in a product: invert E[(x+u)^k r] = Σ_j even C(k,j)(j-1)!! E[x^(k-j) s^j r]
    q = exact(model({"m": "y ~ me(x, sx) + I(x^2)"}), ROWS)["m"]
    powers = [0, 1, 2]                       # the design's powers of x: 1, x, x²
    A = np.array([[latent(a + b, 0, np.ones(N)) for b in powers] for a in powers])
    rhs = np.array([latent(a, 0, Y) for a in powers])
    ref = np.linalg.solve(A, rhs)
    check("me(x) with I(x^2): Gaussian moment corrections to every power", q.ok and close(coef(q), ref, 1e-7),
          (q.raw, ref))
    big = exact(model({"m": "y ~ me(x, 3) + z"}), ROWS)["m"]
    check("an error sd beyond the data's spread fails the fit (the corrected Gram is not PSD)", not big.ok, big.raw)
    noisy = model({"m": "y ~ me(x, sx) + z"}).fit(ROWS, bounds=ROW, scale=1.)["m"]
    check("a noisy me() fit releases", noisy.raw is not None)
    for formula, needle in [("y ~ me(x)", "me(x, sd)"), ("y ~ me(x, -1)", "sd")]:
        got = message(lambda: model({"m": formula}).plan())
        check(f"{formula} refused: {needle}", needle in got, got)


def section_sigma_by_group():
    f = exact(model({"m": ("y2 ~ x + z", {"sigma": "g"})}), ROWS)["m"]
    X = design(XOBS, Z)
    # feasible GLS to convergence: σ_g² = RSS_g / n_g, weights 1/σ_g²
    w = np.ones(N)
    for _ in range(200):
        b = np.linalg.solve(X.T @ (w[:, None] * X), X.T @ (w * Y2))
        r = Y2 - X @ b
        s2 = {g: np.mean(r[G == g] ** 2) for g in "ABC"}
        w = np.array([1 / s2[g] for g in G])
    check("sigma ~ g: coefficients = feasible GLS with σ_g² = RSS_g/n_g", f.ok and close(coef(f), b, 1e-7), (f.raw, b))
    sig = f.raw["sigma"]
    check("sigma ~ g: one residual sd per level", close([sig[g] for g in "ABC"], [np.sqrt(s2[g]) for g in "ABC"], 1e-7),
          (sig, s2))
    check("sigma ~ g: the levels' sds are ordered as simulated", sig["A"] < sig["B"] < sig["C"], sig)
    loud = model({"m": ("y2 ~ x + z", {"sigma": "g"})}).fit(ROWS, bounds=ROW, scale=5.)["m"]
    check("sigma under heavy noise: a fitted state with finite sds, or a failure with sigma null",
          (loud.ok and all(np.isfinite(v) for v in loud.raw["sigma"].values())) or (not loud.ok and loud.raw.get("sigma") is None),
          loud.raw)
    for options, needle in [({"sigma": "h"}, "unknown factor 'h'"), ({"sigma": "g", "estimator": "scaler"}, "least squares")]:
        got = message(lambda: model({"m": ("y2 ~ x + z", options)}).plan())
        check(f"sigma refused: {needle}", needle in got, got)
    got = message(lambda: Model({"m": "y ~ me(x, sx) + (1 | id)"}, columns=COLUMNS, factors=FACTORS,
                                keys={"id": "equality"}, max_rows=N).plan())
    check("me() with a block is refused with the reason", "per-key statistics" in got, got)


def section_review():
    full = lambda eqs, scale=0.: model(eqs).fit(ROWS, bounds=ROW, scale=scale)
    # no classical (OLS) covariance for a corrected or a weighted fit
    for opts in [("y ~ me(x, sx) + z", {"standard_errors": True}), ("y2 ~ x + z", {"sigma": "g", "standard_errors": True})]:
        f = full({"m": opts})
        check(f"{opts[0]} {sorted(opts[1])}: no sampling covariance", raises(lambda: f._covariance("m", "sampling")))
    # sigma with a prior: the conjugate posterior given the level variances, in any units
    X = design(XOBS, Z)
    m, sd = np.array([.5, .5]), np.array([.3, 2.])
    for unit in [1., 10.]:
        rows = [dict(r, y2=r["y2"] * unit) for r in ROWS]
        cols = {**COLUMNS, "y2": 9. * unit}
        f = exact(Model({"m": ("y2 ~ x + z", {"sigma": "g", "prior": {"mean": list(m * unit), "sd": list(sd * unit)}})},
                        columns=cols, factors=FACTORS, max_rows=N), rows)["m"]
        w = np.array([1 / f.raw["sigma"][g] ** 2 for g in G])
        D = np.diag([0., *(1 / (sd * unit) ** 2)])
        y = Y2 * unit
        ref = np.linalg.solve(X.T @ (w[:, None] * X) + D, X.T @ (w * y) + D @ np.r_[0., m * unit])
        check(f"sigma + prior (units ×{unit:g}): (X′WX + D)⁻¹(X′Wy + Dm), W = 1/σ_g²", f.ok and close(coef(f), ref, 1e-7 * unit),
              (coef(f), ref))
        check(f"sigma + prior (units ×{unit:g}): no conjugate posterior with one σ", f.posterior is None, f.posterior)
    # sigma with ridge: weights normalized to Σ n_k w_k = n
    f = exact(model({"m": ("y2 ~ x + z", {"sigma": "g", "penalty": {"ridge": 3.}})}), ROWS)["m"]
    w = np.array([1 / f.raw["sigma"][g] ** 2 for g in G])
    w *= N / w.sum()
    P = np.diag([0., 3., 3.])
    ref = np.linalg.solve(X.T @ (w[:, None] * X) + P, X.T @ (w * Y2))
    check("sigma + ridge: (X′WX + αI)⁻¹X′Wy with Σ w = n", close(coef(f), ref, 1e-7), (coef(f), ref))
    # the noise covariance of the iterated fit
    sds = []
    for scale in [.01, .02]:
        f = full({"m": ("y2 ~ x + z", {"sigma": "g", "variances": True})}, scale)["m"]
        C = np.array(f.raw["noise_covariance"])
        check(f"sigma + variances at scale {scale}: a finite, symmetric PSD noise covariance",
              np.all(np.isfinite(C)) and close(C, C.T, 1e-12) and np.linalg.eigvalsh(C).min() > -1e-12, C)
        sds.append(np.sqrt(np.diag(C)))
    # (each scale is a fresh draw, and the level variances move with it)
    ratio = sds[1] / sds[0]
    check("sigma + variances: the noise sds about double with the scale", np.all((1.5 < ratio) & (ratio < 2.7)), sds)
    # me() of a lagged column on a series
    srows = [dict(r, id=0, t=i) for i, r in enumerate(ROWS)]
    smodel = Model({"m": "y ~ me(lag(x, 1), sx)"}, columns=COLUMNS, factors=FACTORS, keys={"id": "equality", "t": "index"},
                   max_rows=N, series=(["id"], "t"))
    f = exact(smodel, srows)["m"]
    Xl = np.c_[np.ones(N - 1), XOBS[:-1]]
    A = Xl.T @ Xl
    A[1, 1] -= np.sum(SX[:-1] ** 2)
    ref = np.linalg.solve(A, Xl.T @ Y[1:])
    check("me(lag(x, 1), sx): the sd read at the lagged row", f.ok and close(coef(f), ref, 1e-8), (f.raw, ref))
    # me() with levels: each level's fit is corrected within the level
    f = exact(model({"m": ("y ~ me(x, sx) + z", {"levels": ["g"]})}), ROWS)["m"]
    got = f.raw["levels"][0]
    for state, g in zip(got, ["B", "C", "A"]):
        k = G == g
        Xg = np.c_[np.ones(k.sum()), XOBS[k], Z[k]]
        A = Xg.T @ Xg
        A[1, 1] -= np.sum(SX[k] ** 2)
        ref = np.linalg.solve(A, Xg.T @ Y[k])
        check(f"me() with levels: level {g} corrected within the level",
              close([state["intercept"][0], *state["coefficients"][0]], ref, 1e-8), (state, ref))
