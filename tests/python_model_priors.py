"""Gaussian priors on coefficients (experiments/improvements.md, batch F2)."""
import math

import numpy as np

from python_model import *
from opendp.model import Model


XS = [-2., -1., 0., 1., 2., 3., .5, -1.5]
ROWS = [dict(x=x, z=-1 - x + i % 3, y=3 + 2 * x - z_ + (-1) ** i * .5)
        for i, (x, z_) in enumerate(zip(XS, [(-1 - x + i % 3) for i, x in enumerate(XS)]))]
COLUMNS = {"x": 3., "z": 6., "y": 20.}
N = len(ROWS)
X = np.c_[np.ones(N), [r["x"] for r in ROWS], [r["z"] for r in ROWS]]
Y = np.array([r["y"] for r in ROWS])


def fit(options, rows=ROWS, scale=0.):
    model = Model({"m": ("y ~ x + z", {"response_gram": True, **options})}, columns=COLUMNS, max_rows=N)
    return model.fit(rows, bounds=ROW, scale=scale)["m"]


def conjugate(m, sd, s2):
    """The textbook posterior with a flat intercept: precision X'X/σ² + diag(0, 1/sd²)."""
    D = np.diag([0., *(1 / np.square(sd))])
    A = X.T @ X / s2 + D
    cov = np.linalg.inv(A)
    return cov @ (X.T @ Y / s2 + D @ np.r_[0., m]), cov


def section_prior_limits():
    ols = np.linalg.lstsq(X, Y, rcond=None)[0]
    f = fit({"prior": {"sd": 1e8, "sigma": 1.}})
    check("a very wide prior gives OLS", f.ok and close(coef(f), ols, 1e-6), (f.raw, ols))
    ridge = fit({"penalty": {"ridge": 4.}})
    f = fit({"prior": {"mean": 0., "sd": .5, "sigma": 1.}})
    check("prior N(0, 0.5²) with σ = 1 = ridge at α = σ²/sd² = 4", close(coef(f), coef(ridge), 1e-9),
          (f.raw, ridge.raw))


def section_conjugate_posterior():
    m, sd, sigma = np.array([1.5, -.5]), np.array([.4, 2.]), .8
    f = fit({"prior": {"mean": list(m), "sd": list(sd), "sigma": sigma}})
    mean, cov = conjugate(m, sd, sigma ** 2)
    check("posterior mean = the conjugate posterior (numpy)", close(coef(f), mean, 1e-9), (coef(f), mean))
    check("posterior covariance on an exact release = σ²(X'X + diag(0, σ²/sd²))⁻¹",
          close(f.posterior["covariance"], cov, 1e-9), (f.posterior, cov))
    check("posterior sd = sqrt of its diagonal", close(f.posterior["sd"], np.sqrt(np.diag(cov)), 1e-9))
    check("posterior sigma is the one given", math.isclose(f.posterior["sigma"], sigma, rel_tol=1e-12))
    # σ estimated from the release: the OLS residual variance RSS/(n − k)
    ols = np.linalg.lstsq(X, Y, rcond=None)[0]
    s2 = np.sum((Y - X @ ols) ** 2) / (N - 3)
    f = fit({"prior": {"mean": list(m), "sd": list(sd)}})
    mean, cov = conjugate(m, sd, s2)
    check("σ from the release = sqrt(RSS/(n − k))", math.isclose(f.posterior["sigma"], math.sqrt(s2), rel_tol=1e-9),
          (f.posterior["sigma"], math.sqrt(s2)))
    check("with σ estimated: posterior mean = conjugate at σ̂²", close(coef(f), mean, 1e-9), (coef(f), mean))
    check("with σ estimated: posterior covariance = conjugate at σ̂² (exact release)",
          close(f.posterior["covariance"], cov, 1e-9))


def section_prior_with_noise():
    f = fit({"prior": {"mean": 0., "sd": 1., "sigma": 1.}, "variances": True}, scale=1.)
    noise = np.array(f.raw["noise_covariance"])
    post = np.array(f.posterior["covariance"])
    extra = post - noise
    check("with noise: posterior covariance = conjugate part + the noise covariance (the rest is PSD)",
          f.ok and np.all(np.linalg.eigvalsh((extra + extra.T) / 2) > -1e-9), (post, noise))
    check("with noise: the posterior sd exceeds the noise sd", np.all(np.array(f.posterior["sd"]) > np.sqrt(np.diag(noise))))
    plain = fit({"prior": {"mean": 0., "sd": 1., "sigma": 1.}}, scale=1.)
    check("the posterior includes the noise without variances=True too", plain.ok and plain.posterior is not None)


def section_prior_clips_and_errors():
    wide = {"radius": 1e6, "center": [0., 0.], "scale": [2., 3.]}
    p = {"mean": [1., -.5], "sd": [.4, 2.], "sigma": .8}
    a, b = fit({"prior": p}), fit({"prior": p, "clip": wide})
    check("a design clip that clips nothing leaves the posterior in raw units unchanged",
          close(coef(a), coef(b), 1e-9) and close(a.posterior["covariance"], b.posterior["covariance"], 1e-9), (a.raw, b.raw))
    rc = fit({"prior": p, "response_clip": {"radius": 1e6, "center": [1.], "scale": [4.]}})
    check("a response clip that clips nothing leaves the posterior unchanged",
          close(coef(a), coef(rc), 1e-9) and close(a.posterior["covariance"], rc.posterior["covariance"], 1e-9),
          (a.raw, rc.raw))

    def error(**options):
        try:
            Model({"m": ("y ~ x + z", options)}, columns=COLUMNS, max_rows=N).plan()
        except ValueError as e:
            return str(e)
        return ""
    for options, needle in [({"prior": {"sd": 1.}, "penalty": {"ridge": 1.}}, "not both"),
                            ({"prior": {"sd": -1.}}, "positive"),
                            ({"prior": {"mean": 0.}}, "needs sd"),
                            ({"prior": {"sd": 1., "scale": 2.}}, "unknown prior key 'scale'")]:
        got = error(**options)
        check(f"refused: {needle}", needle in got, got)
    f = fit({"prior": {"mean": [0., 0., 0.], "sd": 1.}})
    check("a prior mean of the wrong length fails the fit", not f.ok, f.raw)


def section_standardized_penalties():
    """`standardize` puts any penalty or prior on the coefficients of the terms scaled by their
    standard deviations: the same as fitting the scaled terms and mapping back to raw units."""
    raw = np.array([[r["x"], r["z"]] for r in ROWS])
    mu, sd = raw.mean(axis=0), raw.std(axis=0)
    scaled = [dict(x=(r["x"] - mu[0]) / sd[0], z=(r["z"] - mu[1]) / sd[1], y=r["y"]) for r in ROWS]
    T = np.eye(3)
    T[0, 1:] = -mu / sd
    T[1:, 1:] = np.diag(1 / sd)
    for options in ({"penalty": {"ridge": 3.}}, {"penalty": {"lasso": .3}},
                    {"penalty": {"elastic_net": [.4, .5]}},
                    {"penalty": {"adaptive": [.2, [1., 2.]]}},
                    {"penalty": {"matrix": [[2., .5], [.5, 1.]]}},
                    {"prior": {"mean": [1., -.5], "sd": [.5, 2.], "sigma": 1.}}):
        f = fit({**options, "standardize": True})
        g = fit(options, rows=scaled)
        check(f"standardize with {options}: the scaled fit in raw units",
              f.ok and g.ok and close(coef(f), T @ coef(g), 1e-7), (f.raw, g.raw))
        if "prior" in options:
            check("standardized prior: the scaled posterior in raw units",
                  close(f.posterior["covariance"], T @ np.array(g.posterior["covariance"]) @ T.T, 1e-9))


def section_standardized_blocks():
    """The standardize scales are the terms' pooled standard deviations, whatever the fixed
    effects read: an absorbed or between block, sigma ~ g and a random intercept all fit, and
    a standardized ridge matches the unstandardized one with the penalty α·sⱼ² written out."""
    rows = [dict(id=i % 3, g="AB"[i % 2], x=float((i * 7) % 5 - 2), z=float((i * 3) % 4 - 1.5))
            for i in range(12)]
    for r in rows:
        r["y"] = 1 + 2 * r["x"] - r["z"] + r["id"] + (.5 if r["g"] == "B" else -.3)
    var = np.array([[r["x"], r["z"]] for r in rows]).var(axis=0)
    cols = {"x": 3., "z": 3., "y": 20., "g": None}
    for formula, options in [("y ~ x+z+absorb(id)", {}), ("y ~ x+z+between(id)", {}),
                             ("y ~ x+z", {"sigma": "g"}), ("y ~ x+z+(1 | id)", {})]:
        def one(**penalty):
            m = Model({"m": (formula, {**penalty, **options})}, columns=cols, factors={"g": {"levels": ["A", "B"]}},
                      keys={"id": "equality"}, max_rows=12)
            return exact(m, rows)["m"]
        f = one(penalty={"ridge": 1.}, standardize=True)
        g = one(penalty={"matrix": np.diag(var).tolist()})
        check(f"standardize with {formula} {options}: fits, = ridge α·var written out",
              f.ok and g.ok and close(f.states[0]["coefficients"], g.states[0]["coefficients"], 1e-9),
              (f.raw, g.raw))
