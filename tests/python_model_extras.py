"""Response clips and statistic reads (experiments/improvements.md, item 8)."""
import math

import numpy as np

from python_model import *
from opendp.model import Model


def clip_rows(U, radius):
    """Pull each row of U into the L2 ball of the radius, as the row map does."""
    norms = np.linalg.norm(U, axis=1)
    scale = np.where(norms > radius, radius / np.where(norms > 0, norms, 1), 1.)
    return U * scale[:, None]


XS = [-2., -1., 0., 1., 2., 3.]
ROWS = [dict(x=x, y=3 + 2 * x + (-1) ** i * 4, z=-1 - x + i % 3, o=.5 * i) for i, x in enumerate(XS)]
COLUMNS = {"x": 3., "y": 20., "z": 10., "o": 3.}


def ols_fit(U, x):
    X = np.c_[np.ones(len(x)), x]
    return np.linalg.lstsq(X, U, rcond=None)[0]


def section_response_clip():
    x = np.array([r["x"] for r in ROWS])
    Y = np.array([[r["y"], r["z"]] for r in ROWS])
    c, s = np.array([1., -2.]), np.array([2., 3.])
    plain = exact(Model({"m": "y + z ~ x"}, columns=COLUMNS, max_rows=6), ROWS)["m"].raw["states"][0]
    wide = {"radius": 1e6, "center": list(c), "scale": list(s)}
    loose = exact(Model({"m": ("y + z ~ x", {"response_clip": wide})}, columns=COLUMNS, max_rows=6), ROWS)["m"].raw
    check("a response clip that clips nothing gives the plain fit, in raw units",
          close(loose["states"][0]["intercept"], plain["intercept"], 1e-9) and
          close(loose["states"][0]["coefficients"], plain["coefficients"], 1e-9), (loose, plain))
    tight = {"radius": 1.5, "center": list(c), "scale": list(s)}
    got = exact(Model({"m": ("y + z ~ x", {"response_clip": tight})}, columns=COLUMNS, max_rows=6), ROWS)["m"].raw
    beta = ols_fit(clip_rows((Y - c) / s, 1.5), x)
    check("two responses clipped jointly in an L2 ball: intercepts c + s·a",
          close(got["states"][0]["intercept"], c + s * beta[0], 1e-9), got)
    check("two responses clipped jointly in an L2 ball: slopes s·b",
          close(np.array(got["states"][0]["coefficients"])[:, 0], s * beta[1], 1e-9), got)

    # The offset is folded into the clipped response; predictions add it back.
    o = np.array([r["o"] for r in ROWS])
    y = Y[:, 0]
    model = Model({"m": ("y ~ x + offset(o)", {"response_clip": {"radius": 1.5, "center": [.5], "scale": [2.]}})},
                  columns=COLUMNS, max_rows=6)
    fit = exact(model, ROWS)
    u = np.clip((y - o - .5) / 2., -1.5, 1.5)
    a, b = ols_fit(u, x)
    check("offset with a response clip: intercept .5 + 2a, slope 2b",
          close([fit["m"].intercept, fit["m"].coefficients["x"]], [.5 + 2 * a, 2 * b], 1e-9), fit["m"].raw)
    check("offset with a response clip: predictions add the raw offset",
          close(fit.predict("m", ROWS), .5 + 2 * a + 2 * b * x + o, 1e-9))

    # The clip lowers the sensitivity of the response's statistics.
    big = {"x": 3., "y": 100.}
    raw_map = Model({"m": "y ~ x"}, columns=big, max_rows=6).map(ROW)
    clipped_map = Model({"m": ("y ~ x", {"response_clip": {"radius": 1.}})}, columns=big, max_rows=6).map(ROW)
    check("a response clip of radius 1 lowers the map of |y| ≤ 100", clipped_map < raw_map / 10,
          (clipped_map, raw_map))

    # A lasso's l1 weight is in the raw response's units.
    lasso = {"penalty": {"lasso": .1}}
    l_plain = exact(Model({"m": ("y ~ x", lasso)}, columns=COLUMNS, max_rows=6), ROWS)["m"]
    l_clip = exact(Model({"m": ("y ~ x", {**lasso, "response_clip": {"radius": 1e6, "scale": [4.]}})},
                         columns=COLUMNS, max_rows=6), ROWS)["m"]
    check("a lasso with a response scale gives the raw lasso fit",
          close([l_clip.intercept, l_clip.coefficients["x"]], [l_plain.intercept, l_plain.coefficients["x"]], 1e-7),
          (l_clip.raw, l_plain.raw))
    check("a response clip with the wrong number of centers is refused",
          raises(lambda: Model({"m": ("y + z ~ x", {"response_clip": {"radius": 1, "center": [0.]}})},
                               columns=COLUMNS, max_rows=6).plan()))
    check("a response clip without an intercept must be centered at 0",
          raises(lambda: Model({"m": ("y ~ 0 + x", {"response_clip": {"radius": 1, "center": [1.]}})},
                               columns=COLUMNS, max_rows=6).plan()))


def section_reads():
    model = Model({"m": ("y ~ x", {"response_gram": True})}, columns=COLUMNS, max_rows=6)
    release = model.fit(ROWS, bounds=ROW, scale=1.).release
    stats = [["x"], ["x", "y"], ["x"]]
    values, cov = release.read_joint("m", stats)
    single = [release.read("m", *p) for p in stats]
    check("joint reads equal the single reads", values == [v for v, _ in single], (values, single))
    check("the joint covariance has the single variances on its diagonal",
          close(np.diag(cov), [v for _, v in single], 0.), cov)
    check("a statistic read twice has covariance equal to its variance", cov[0][2] == cov[0][0], cov)
    check("the joint covariance is symmetric", close(cov, np.array(cov).T, 0.), cov)

    # Per-group products, as a within (absorbed) fit reads them.
    rows = [dict(r, id=i % 2) for i, r in enumerate(ROWS)]
    within = Model({"w": "y ~ x + absorb(id)"}, columns=COLUMNS, keys={"id": "equality"}, max_rows=6)
    r = exact(within, rows).release
    got, var = r.read("w", by=["id"], left=["x"], right=["y"])
    want = sum(sum(q["x"] for q in rows if q["id"] == g) * sum(q["y"] for q in rows if q["id"] == g) /
               sum(1 for q in rows if q["id"] == g) for g in (0, 1))
    check("per-group read Σ_g (Σx)(Σy)/n_g", math.isclose(got, want, abs_tol=1e-12) and var == 0, (got, want))
    joint, _ = r.read_joint("w", [{"by": ["id"], "left": ["x"], "right": ["y"]}, ["x", "y"]])
    check("per-group and pooled reads together", math.isclose(joint[0], want, abs_tol=1e-12), joint)
    check("a per-group read takes left and right, not a product", raises(lambda: r.read("w", "x", by=["id"])))
    check("an unknown key is not in the release", raises(lambda: r.read("w", by=["nope"], left=["x"], right=["y"])))


def section_preview():
    model = Model({"m": ("y ~ x", {"response_gram": True})}, columns=COLUMNS, max_rows=6)
    preview = model.preview(scale=1.)
    stats = dict(preview["statistics"]["m"])
    release = model.fit(ROWS, bounds=ROW, scale=1.).release
    check("preview: the sd of Σx·y is the read's noise sd",
          math.isclose(stats["the sum of x·y"], math.sqrt(release.read("m", "x", "y")[1]), rel_tol=1e-12), stats)
    check("preview: the sd of the row count is the read's noise sd",
          math.isclose(stats["the row count"], math.sqrt(release.read("m")[1]), rel_tol=1e-12), stats)
    check("preview: every statistic has a noise sd", all(v is not None and v > 0 for v in stats.values()), stats)
    fixed = Model({"m": "y ~ x"}, columns=COLUMNS, max_rows=6, fixed=True).preview(scale=1.)
    check("preview: a fixed-size table's row count is public (sd 0)",
          dict(fixed["statistics"]["m"])["the row count"] == 0, fixed)
    calibrated = model.preview(bounds=ROW, privacy_loss=("zCDP", .5))
    fitted = model.fit(ROWS, bounds=ROW, privacy_loss=("zCDP", .5))
    check("preview: the calibrated scale is the one fit uses", calibrated["scale"] == fitted.release.scale,
          (calibrated["scale"], fitted.release.scale))
    check("preview: calibrating needs bounds", raises(lambda: model.preview(privacy_loss=("zCDP", .5))))
    # Coefficient noise at public rows, against a low-noise fit on the same rows.
    at = model.preview(scale=.01, rows=ROWS)["coefficients"]["m"]
    noisy = Model({"m": ("y ~ x", {"response_gram": True, "variances": True})}, columns=COLUMNS, max_rows=6)
    sds = [math.sqrt(v) for v in noisy.fit(ROWS, bounds=ROW, scale=.01)["m"].variances]
    check("preview: coefficient noise sd at public rows ≈ a low-noise fit's (within 5%)",
          close([at["intercept"], at["x"]], sds, 0.05 * max(sds)), (at, sds))


def section_standard_errors():
    """Item 9: classical standard errors, sampling σ²(X′X)⁻¹ plus noise."""
    x = np.array([r["x"] for r in ROWS])
    z = np.array([r["z"] for r in ROWS])
    X = np.c_[np.ones(6), x, z]
    Y = np.array([[r["y"], r["o"]] for r in ROWS])
    b = np.linalg.lstsq(X, Y, rcond=None)[0]
    E = Y - X @ b
    S = E.T @ E / (6 - 3)
    P = np.linalg.inv(X.T @ X)
    f = exact(Model({"m": ("y ~ x + z", {"standard_errors": True})}, columns=COLUMNS, max_rows=6), ROWS)["m"]
    want = np.sqrt(S[0, 0] * np.diag(P))
    check("standard errors on an exact release = numpy OLS", close(f.standard_errors, want, 1e-9),
          (f.standard_errors, want))
    f = exact(Model({"m": ("y + o ~ x + z", {"standard_errors": True})}, columns=COLUMNS, max_rows=6), ROWS)["m"]
    # state order: the intercepts, then each response's coefficients
    order = [(0, 0), (1, 0), (0, 1), (0, 2), (1, 1), (1, 2)]
    cov = np.array([[S[a, c] * P[i, j] for (c, j) in order] for (a, i) in order])
    check("two responses: the sampling covariance Σ ⊗ (X′X)⁻¹ in state order",
          close(f.sampling_covariance, cov, 1e-9), (f.sampling_covariance, cov))
    noisy = Model({"m": ("y ~ x + z", {"standard_errors": True})}, columns=COLUMNS, max_rows=6)
    f = noisy.fit(ROWS, bounds=ROW, scale=1.)["m"]
    total = np.diag(f.sampling_covariance) + np.array(f.variances)
    check("with noise: the squared standard errors are sampling plus noise variances",
          close(np.square(f.standard_errors), total, 1e-9 * max(total)), (f.standard_errors, total))
    wide = {"radius": 1e6, "center": [0., 0.], "scale": [2., 1.]}
    plain = exact(Model({"m": ("y ~ x + z", {"standard_errors": True})}, columns=COLUMNS, max_rows=6), ROWS)["m"]
    clipped = exact(Model({"m": ("y ~ x + z", {"standard_errors": True, "clip": wide})}, columns=COLUMNS,
                          max_rows=6), ROWS)["m"]
    check("a clip that clips nothing gives the same standard errors, in raw units",
          close(clipped.standard_errors, plain.standard_errors, 1e-9), (clipped.standard_errors, plain.standard_errors))
    check("standard errors are for least squares", raises(lambda: Model(
        {"m": ("x ~ x + z", {"standard_errors": True, "estimator": "scaler"})}, columns=COLUMNS, max_rows=6).plan()))


def section_options():
    """The native specification reader is the one place that knows the options."""
    def error(**options):
        try:
            Model({"m": ("y ~ x", options)}, columns=COLUMNS, max_rows=6).plan()
        except ValueError as e:
            return str(e)
        return ""
    check("an unknown option is refused by name", "unknown equation option 'weights'" in error(weights="o"),
          error(weights="o"))
    check("an unknown clip key is refused by name", "unknown clip key 'radios'" in error(clip={"radios": 1.}))
    m = exact(Model({"m": ("y ~ x", {"clip": {"radius": 1e6, "center": 0., "scale": 2.}})}, columns=COLUMNS,
                    max_rows=6), ROWS)["m"]
    try:
        exact(Model({"m": "y ~ x"}, columns=COLUMNS, max_rows=6), ROWS, {"m": ("y ~ x", {"weights": "o"})})
        refit = ""
    except ValueError as e:
        refit = str(e)
    check("a refit with an unknown option names it", "unknown equation option 'weights'" in refit, refit)
    check("a bare center and scale read as lists of one", m.ok and close(m.coefficients["x"], ols_fit(
        np.array([r["y"] for r in ROWS]), np.array(XS))[1], 1e-9), m.error)
