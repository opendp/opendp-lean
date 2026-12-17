"""Synthetic study of person-private mixed-effects estimators. See mixed_effects_feasibility.md."""

import argparse
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

import numpy as np
from scipy.optimize import minimize, minimize_scalar, nnls

import opendp.prelude as dp


DESIGN = [[], [0], [1]]
PERSON = ("unit", [(1, [], [])])
CROSS = ("unit", [(1, [0], []), (1, [], [0])])
SLOPE = ("unit", [(1, [0], [0])])
SITE = (0, [(1, [], [])])
RESIDUAL = ("row", [(1, [], [])])
COMPONENTS = {
    "intercept": [PERSON, RESIDUAL],
    "slope": [PERSON, CROSS, SLOPE, RESIDUAL],
    "site": [PERSON, CROSS, SLOPE, SITE, RESIDUAL],
}
CAPS = [Fraction(1, 12), Fraction(1, 2)]
SIZE_CAP = 8
BETA = np.array([.25, .5])


def reduce(outer, inner, left, right):
    return {"reduce": [(outer, inner, left, right, 1)]}


class Plan:
    def __init__(self, model, max_people, row_cap, augmentation=None):
        self.k = len(COMPONENTS.get(model, []))
        self.augmentation = augmentation
        weighted = augmentation == "weighted"
        fields = [(1, 1.), (1, 3.)] + ([(1, 1.), (1, 1.)] if weighted else [])
        domain = dp.grouped_moments_domain(
            fields, max_units=max_people, max_rows_per_unit=row_cap,
            shared_inner=True, time_key=1, slots=row_cap,
        )
        if model == "pooled":
            requests = [reduce("row", "all", a + b, [])
                        for a, b in [([], []), ([], [0]), ([], [1]), ([0], [0]), ([0], [1])]]
        else:
            requests = [{"covariance": (DESIGN, COMPONENTS[model])}]
        if augmentation == "normalized":
            requests += [reduce("all", "unit", a, b) for a, b in [([], []), ([], [0]), ([0], [0])]]
        if weighted:
            requests += [reduce("unit", "all", a, b) for a, b in [([2], []), ([3], []), ([3], [0])]]
        self.tx, views = dp.t.compile_moment_views(
            domain, dp.symmetric_distance(), consumers={"model": requests},
        )
        self.view = views["model"]
        self.adjoint = np.array([self.view.adjoint(row.tolist()) for row in np.eye(len(self.view))], float)

    def calibrate(self, rho):
        scale = math.nextafter(float(self.tx.map(1)) / math.sqrt(2 * float(rho)), math.inf)
        cap = dp.PrivacyBudget(zCDP=(rho, 0))
        measurement = self.tx >> dp.m.then_gaussian(scale=scale)
        assert measurement.check(1, cap)
        return scale, measurement

    def decode(self, z):
        return np.asarray(self.view(z))

    def unpack(self, logical):
        k = self.k
        return logical[:9*k].reshape(k, 3, 3), logical[9*k:9*k+k*k].reshape(k, k)

    def correction_statistic(self, logical, t):
        aa, ab, bb = logical[-3:]
        multiplier = t[-1, 0, 0] if self.augmentation == "normalized" else SIZE_CAP
        return multiplier * np.array([[aa, ab], [ab, bb]])


@dataclass(frozen=True)
class Case:
    name: str
    model: str
    people: int
    size: int | None
    weak: bool = False
    weak_x: bool = False
    layout: str = "crossed"


CASES = [
    Case("I256", "intercept", 256, 4),
    Case("I4096", "intercept", 4096, 4),
    Case("Iweak", "intercept", 4096, 4, weak=True),
    Case("R256", "intercept", 256, None),
    Case("R4096", "intercept", 4096, None),
    Case("S256", "slope", 256, 4),
    Case("S4096", "slope", 4096, 4),
    Case("Sweak", "slope", 4096, 4, weak=True),
    Case("SweakX", "slope", 4096, 4, weak_x=True),
    Case("C256", "site", 256, 4),
    Case("C4096", "site", 4096, 4),
    Case("Cnear", "site", 4096, 4, layout="near"),
    Case("Ilarge", "intercept", 16384, 8),
    Case("Slarge", "slope", 16384, 8),
    Case("Clarge", "site", 16384, 8),
]


@dataclass
class Sample:
    person: np.ndarray
    site: np.ndarray
    w: np.ndarray
    sizes: np.ndarray
    theta: np.ndarray

    def records(self, weighted=False):
        records = [[] for _ in self.sizes]
        for p, s, (_, x, y) in zip(self.person.tolist(), self.site.tolist(), self.w.tolist(), strict=True):
            unit = records[p]
            fields = [[x], [y]]
            if weighted:
                weight = self.sizes[p].item() / SIZE_CAP
                fields += [[weight], [weight*x]]
            unit.append(([s, len(unit)], fields))
        return records

    def a(self):
        sums = np.column_stack([np.bincount(self.person, weights=x) for x in self.w[:, :2].T])
        return sums.T @ sums


def simulate(case, rng):
    def signs(shape):
        return 2*rng.integers(0, 2, shape) - 1

    n = case.people
    sizes = rng.integers(1, SIZE_CAP+1, n) if case.size is None else np.full(n, case.size)
    p = np.repeat(np.arange(n), sizes)
    slot = np.arange(len(p)) - np.repeat(np.cumsum(sizes) - sizes, sizes)
    if case.layout == "crossed":
        site = (p + slot * (2*(p//max(1, n//8)) + 1)) % max(2, n//8)
    elif case.layout == "near":
        site = np.where((p % 32 == 0) & (slot == 0), (p+1) % n, p)
    else:
        site = p.copy()
    x = signs(len(p))
    if case.weak_x:
        x = .875 * signs(n)[p] + .125 * x
    if case.model == "intercept":
        sd = .125 if case.weak else .5
        y = sd * signs(n)[p]
        theta = [sd**2]
    else:
        b10, b11 = (.03125, .0625) if case.weak else (.25, .375)
        u, v = signs((2, n))
        y = .5*u[p] + (b10*u[p] + b11*v[p])*x
        theta = [.25, .5*b10, b10*b10+b11*b11]
    if case.model == "site":
        y = y + .375*signs(int(site.max())+1)[site]
        theta.append(.375**2)
    y = y + BETA[0] + BETA[1]*x + .5*signs(len(p))
    assert np.max(np.abs(y)) <= 3
    return Sample(p, site, np.column_stack((np.ones(len(p)), x, y)), sizes, np.array([*theta, .25]))


def dense(sample, model):
    """Independent row-index oracle on tiny samples, never called by a fit."""
    p, site, w = sample.person, sample.site, sample.w
    x = w[:, 1]
    person = (p[:, None] == p).astype(float)
    residual = np.eye(len(p))
    ks = [person]
    divisor = [sample.sizes[p]]
    if model != "intercept":
        ks += [person * (x[:, None] + x), person * x[:, None] * x]
        divisor += [sample.sizes[p]]*2
    if model == "site":
        ks.append((site[:, None] == site).astype(float))
        divisor.append(np.bincount(site)[site])
    ks.append(residual)
    divisor.append(np.ones(len(p)))
    k = np.asarray(ks)
    q = k / np.asarray(divisor)[:, :, None]
    return w.T @ q @ w, np.einsum("aij,bji->ab", q, k), q, k


def positive_gram(g):
    eig = np.linalg.eigvalsh(g)
    return eig[0] > 1e-10 * max(1., eig[-1])


def logdet(g):
    return 2*np.log(np.diag(np.linalg.cholesky(g))).sum()


def pooled(g, xy):
    return np.linalg.solve(g, xy) if positive_gram(g) else None


def residuals(t, beta):
    c = np.r_[-beta, 1.]
    return c @ t @ c


def corrected(t, d, a):
    g, b = t[-1, :2, :2], t[0, :2, :2]
    r = np.linalg.inv(g)
    n, groups = t[-1, 0, 0], d[0, 1]
    ra, rb = r @ a, r @ b
    return np.array([[n - 2*np.trace(ra) + np.trace(rb @ ra), groups - np.trace(rb)],
                     [n - np.trace(ra), n - 2]])


def conditioning(d):
    norms = np.linalg.norm(d, axis=0)
    sv = np.linalg.svd(d / np.where(norms == 0, 1., norms), compute_uv=False)
    rank = int(np.count_nonzero(sv > sv[0]*1e-10))
    return rank, sv[0]/sv[-1] if rank == d.shape[1] else math.inf


def feasible(theta, tol=1e-8):
    if len(theta) == 2:
        return bool(np.min(theta) >= -tol)
    a, b, c = theta[:3]
    return bool((a+c)/2 - math.hypot((a-c)/2, b) >= -tol and np.min(theta[3:]) >= -tol)


def linear_fit(d, r):
    if conditioning(d)[0] < d.shape[1]:
        return None
    return np.linalg.solve(d, r)


def constrained(d, r, start, weight=None):
    if start is None:
        return None
    if weight is not None:
        d, r = weight @ d, weight @ r
    if feasible(start, tol=0):
        return start
    # The common scaling leaves the least-squares objective's minimizer unchanged.
    norm = np.linalg.norm(d)
    d, r = d / norm, r / norm
    if len(start) == 2:
        try:
            return nnls(d, r)[0]
        except RuntimeError:
            return None

    # t,u,v describe [[t+u,v],[v,t-u]], with t >= hypot(u,v).
    change = np.eye(len(start))
    change[:3, :3] = [[1, 1, 0], [0, 0, 1], [1, -1, 0]]
    f = d @ change
    initial = np.zeros_like(start)
    initial[0] = initial[3:] = max(1e-3, np.linalg.norm(r))

    def cone(z):
        return z[0] - math.hypot(*z[1:3])

    def cone_grad(z):
        grad = np.zeros_like(z)
        grad[0] = 1
        length = math.hypot(*z[1:3])
        if length:
            grad[1:3] = -z[1:3] / length
        return grad

    def objective(z):
        e = f @ z - r
        return .5 * (e @ e), f.T @ e

    result = minimize(objective, initial, jac=True, method="SLSQP",
                      constraints=[{"type": "ineq", "fun": cone, "jac": cone_grad}],
                      bounds=[(0, None), (None, None), (None, None)] + [(0, None)]*(len(start)-3),
                      options={"ftol": 1e-12, "maxiter": 150})
    if not result.success or not feasible(change @ result.x):
        return None
    z = result.x
    z[0] = max(z[0], math.hypot(*z[1:3]))
    return change @ z


def equation_loadings(t, beta, theta, plan):
    """First derivative of the residual equations in the actual shared encoding."""
    k = plan.k
    c = np.r_[-beta, 1.]
    t_rows = plan.adjoint[:9*k].reshape(k, 3, 3, -1)
    d_rows = plan.adjoint[9*k:9*k+k*k].reshape(k, k, -1)
    moving_beta = np.linalg.solve(t[-1, :2, :2], np.einsum("ijz,j->iz", t_rows[-1, :2], c))
    from_t = np.einsum("i,aijz,j->az", c, t_rows, c) - 2*(t @ c)[:, :2] @ moving_beta
    from_d = -np.einsum("abz,b->az", d_rows, theta)
    return from_t, from_d


def balanced(t, size, reml, repair):
    n = t[-1, 0, 0]
    g = n / size
    p = 2
    if g <= p:
        return None, "count"
    within, between = t[-1] - t[0], t[0]
    # The intercept is entirely between people. The actual checked view
    # aliases these entries, so the identity also holds on a noisy draw.
    assert np.all(within[0] == 0) and np.all(within[:, 0] == 0)
    repaired = False
    if repair:
        within, between = within.copy(), between.copy()
        for block in (within[1:, 1:], between):
            eig, basis = np.linalg.eigh(block)
            floor = 1e-6 * n
            if eig[0] < floor:
                repaired = True
                block[:] = (basis * np.maximum(eig, floor)) @ basis.T

    # The finite-ratio predictor block is a positive mixture of a PSD
    # within block and the full-rank pooled block. Check both endpoint SSEs.
    xx, xy, yy = within[1, 1], within[1, 2], within[2, 2]
    g_i = (within + between)[:2, :2]
    beta_i = pooled(g_i, (within + between)[:2, 2])
    if beta_i is None:
        return None, "unbounded" if np.linalg.eigvalsh(g_i)[0] < 0 else "rank"
    if xx < 0 or (xx == 0 and xy != 0):
        return None, "unbounded"
    if yy - (xy*xy/xx if xx > 0 else 0) <= 0 or residuals(within+between, beta_i) <= 0:
        return None, "unbounded"

    df = n - p if reml else n

    def profile(log_ratio):
        gram = within + math.exp(-log_ratio)*between
        x = gram[:2, :2]
        beta = np.linalg.solve(x, gram[:2, 2])
        scale = residuals(gram, beta) / df
        objective = df*(math.log(scale)+1) + g*log_ratio
        if reml:
            objective += logdet(x)
        return objective, beta, scale

    # Always include the zero random-effect boundary. Bracket any interior
    # minimum on the explicit search interval before refining it.
    grid = np.linspace(0, math.log(1e6), 33)
    scores = [profile(z)[0] for z in grid]
    choices = [(scores[0], grid[0]), (scores[-1], grid[-1])]
    for j in range(1, len(grid)-1):
        if scores[j] <= min(scores[j-1], scores[j+1]):
            fit = minimize_scalar(lambda z: profile(z)[0], bounds=(grid[j-1], grid[j+1]),
                                  method="bounded", options={"xatol": 1e-9})
            choices.append((fit.fun, fit.x))
    # An optimum just above ratio 1 can lie below the first grid point.
    if scores[0] < scores[1]:
        fit = minimize_scalar(lambda z: profile(z)[0], bounds=(grid[0], grid[1]),
                              method="bounded", options={"xatol": 1e-9})
        choices.append((fit.fun, fit.x))
    if scores[-1] < scores[-2]:
        fit = minimize_scalar(lambda z: profile(z)[0], bounds=(grid[-2], grid[-1]),
                              method="bounded", options={"xatol": 1e-9})
        choices.append((fit.fun, fit.x))
    _, ratio = min(choices)
    if ratio >= grid[-1]-1e-6:
        return None, "ratio cap"
    _, beta, scale = profile(ratio)
    return (beta, np.array([scale*math.expm1(ratio)/size, scale])), "repaired" if repaired else "ok"


def dense_likelihood(w, v, reml):
    x, y = w[:, :2], w[:, 2]
    vx = np.linalg.solve(v, x)
    beta = np.linalg.solve(x.T @ vx, vx.T @ y)
    error = y - x @ beta
    value = logdet(v) + error @ np.linalg.solve(v, error)
    if reml:
        value += logdet(x.T @ vx)
    return value, beta


def verify_likelihood(rng):
    case = Case("dense", "intercept", 10, 4)
    sample = simulate(case, rng)
    projector = (sample.person[:, None] == sample.person)/case.size
    identity = np.eye(len(sample.w))
    for boundary in (False, True):
        w = sample.w.copy()
        if boundary:
            # A deterministic interior-within/boundary-between fixture.
            w[:, 1] = np.tile([1., 1., -1., -1.], case.people)
            w[:, 2] = w[:, :2] @ BETA + np.tile([1., -1., 1., -1.], case.people)
        else:
            # Gaussian samples are only used by this bounded-size, nonprivate check.
            w[:, 2] = (w[:, :2] @ BETA + 1.2*rng.normal(size=case.people)[sample.person]
                       + .45*rng.normal(size=len(w)))
        t = w.T @ np.array([projector, identity]) @ w
        np.testing.assert_allclose(t[0, 0], t[-1, 0], atol=1e-12)
        t[0, 0] = t[-1, 0]
        t[0, :, 0] = t[-1, :, 0]
        for reml in (False, True):
            for within, between in ((.7, .7), (.5, 2.)):
                dense_value, beta = dense_likelihood(w, within*identity + (between-within)*projector, reml)
                gram = (t[-1]-t[0])/within + t[0]/between
                value = (len(w)-case.people)*math.log(within) + case.people*math.log(between) + residuals(gram, beta)
                if reml:
                    value += logdet(gram[:2, :2])
                np.testing.assert_allclose(value, dense_value, atol=2e-12)
            fit, status = balanced(t, case.size, reml, repair=False)
            assert status == "ok"
            beta, (person_var, noise_var) = fit

            def objective(logs):
                a, b = np.exp(logs[0]), math.exp(logs[0]+logs[1])
                return dense_likelihood(w, a*identity + (b-a)*projector, reml)[0]

            reference = minimize(objective, [-1., .5], method="L-BFGS-B",
                                 bounds=[(-20., 10.), (0., 15.)], options={"ftol": 1e-13, "gtol": 1e-6})
            assert reference.success
            logs = [math.log(noise_var), math.log1p(case.size*person_var/noise_var)]
            np.testing.assert_allclose(logs, reference.x, atol=1e-5)
            np.testing.assert_allclose(objective(logs), reference.fun, atol=1e-8)
            assert (person_var == 0) == boundary
            _, beta_ref = dense_likelihood(w, noise_var*identity + case.size*person_var*projector, reml)
            np.testing.assert_allclose(beta, beta_ref, atol=1e-12)
            print("dense", "boundary" if boundary else "interior", "REML" if reml else "ML",
                  f"theta={numbers([person_var, noise_var])}", f"objective diff={objective(logs)-reference.fun:.2g}")
    bad = t.copy()
    bad[-1, 2, 2] = bad[0, 2, 2] - 1
    assert balanced(bad, case.size, True, repair=False)[1] == "unbounded"
    assert balanced(bad, case.size, True, repair=True)[1] == "repaired"


def validate(plan, sample, model, rng):
    records = sample.records(plan.augmentation == "weighted")
    z = np.array(plan.tx(records))
    logical = plan.decode(z)
    t, d, _, _ = dense(sample, model if model != "pooled" else "intercept")
    if model == "pooled":
        g = t[-1]
        np.testing.assert_allclose(logical, [g[0, 0], g[0, 1], g[0, 2], g[1, 1], g[1, 2]], atol=2e-12)
    else:
        for actual, expected in zip(plan.unpack(logical), (t, d), strict=True):
            np.testing.assert_allclose(actual, expected, rtol=1e-13, atol=2e-12)
        if plan.augmentation:
            np.testing.assert_allclose(plan.correction_statistic(logical, t), sample.a(), atol=2e-12)

    scale, measurement = plan.calibrate(CAPS[-1])
    native = np.array(measurement(records))
    assert not np.array_equal(z, native)
    assert np.all(np.isfinite(plan.decode(native)))
    plan_name = plan.augmentation or model
    print("native", plan_name, f"encoded RMS / scale={np.linalg.norm(native-z)/math.sqrt(len(z))/scale:.3g}")
    if model != "pooled":
        # A mixed T/D residual contrast and a different overlapping contrast.
        beta = BETA
        c = np.r_[-beta, 1.]
        u, v = np.zeros(len(logical)), np.zeros(len(logical))
        u[:9] = v[9*(plan.k-1):9*plan.k] = np.outer(c, c).ravel()
        u[9*plan.k:10*plan.k] = -sample.theta
        v[9*plan.k+plan.k*(plan.k-1):9*plan.k+plan.k**2] = -sample.theta
        a = np.array(plan.view.adjoint(u.tolist()), float)
        b = np.array(plan.view.adjoint(v.tolist()), float)
        expected = scale**2 * (a @ b)
        actual = plan.view.ideal_covariance(u.tolist(), plan.view, v.tolist(), scale=scale)
        np.testing.assert_allclose(float(actual), expected, rtol=1e-13, atol=1e-12)
        for contrast, adjoint in ((u, a), (v, b)):
            noisy_exact = np.array(plan.view.exact(native.tolist()), float)
            np.testing.assert_allclose(contrast @ (noisy_exact-logical), adjoint @ (native-z), atol=2e-11)

        # Check propagation through refitted OLS by a finite difference on the
        # same physical coordinates. Compare local variance to exact decoding
        # in an ideal fixed-sample experiment at a small perturbation scale.
        beta = pooled(t[-1, :2, :2], t[-1, :2, 2])
        j_t, j_d = equation_loadings(t, beta, sample.theta, plan)

        def equations(encoded):
            t1, d1 = plan.unpack(plan.decode(encoded))
            beta1 = pooled(t1[-1, :2, :2], t1[-1, :2, 2])
            return residuals(t1, beta1) - d1 @ sample.theta

        baseline = equations(z)
        direction = rng.normal(size=len(z))
        np.testing.assert_allclose(
            (equations(z+1e-5*direction)-equations(z-1e-5*direction))/2e-5,
            (j_t+j_d) @ direction, rtol=2e-6, atol=2e-7,
        )
        tiny = 1e-4
        steps = rng.normal(size=(512, len(z)))
        observed = np.array([equations(z+tiny*step) - baseline for step in steps])/tiny
        predicted = steps @ (j_t+j_d).T
        np.testing.assert_allclose(np.std(observed, axis=0), np.std(predicted, axis=0), rtol=.002)
        print("ideal fixed sample", plan_name, f"Cov(e_person,e_row)={expected:.5g}",
              f"local SD agreement over {len(steps)} shared draws")


def verify(plans):
    rng = np.random.default_rng(7139)
    for model in ("intercept", "slope", "site", "pooled", "normalized", "weighted"):
        selected = model if model in COMPONENTS else "intercept"
        sample = simulate(Case("check", selected, 12, None), rng)
        validate(plans[model], sample, selected if model != "pooled" else model, rng)

    plan = plans["intercept"]
    counterexamples = [
        (np.zeros(6), np.zeros(6)),
        (np.array([0, 0, .25, .25, -.125, -.375]),
         np.array([.25, .25, 0, 0, -.125, -.375])),
    ]
    person = np.repeat(np.arange(4), [1, 1, 2, 2])
    for y_pair in counterexamples:
        outputs = []
        for j, (x, y) in enumerate(zip(([1, 1, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0]), y_pair, strict=True)):
            sample = Sample(person, person, np.column_stack((np.ones(6), x, y)), np.array([1, 1, 2, 2]), np.zeros(2))
            z = plan.tx(sample.records())
            t, d = plan.unpack(plan.decode(z))
            _, _, q, kernels = dense(sample, "intercept")
            X = sample.w[:, :2]
            m = np.eye(6) - X @ np.linalg.solve(X.T @ X, X.T)
            d_star = np.einsum("aij,bji->ab", q, m @ kernels @ m)
            np.testing.assert_array_equal(t[0, :2, :2], [[6, 2], [2, 2]])
            np.testing.assert_array_equal(t[-1, :2, :2], [[6, 2], [2, 2]])
            np.testing.assert_allclose(corrected(t, d, sample.a()), d_star, atol=1e-13)
            np.testing.assert_allclose(d_star, [[3-j*.5, 2], [3-j*.5, 4]], atol=1e-13)
            if np.any(y):
                assert np.all(residuals(t, pooled(X.T@X, X.T@y)) > 0)
            outputs.append(z)
        assert outputs[0] == outputs[1]
    print("counterexample: equal native releases for both pairs, D*=[[3,2],[3,4]] vs [[2.5,2],[2.5,4]]")

    fixed = simulate(Case("confounded", "site", 64, 4, layout="nested"), rng)
    plan = plans["site"]
    z = np.array(plan.tx(fixed.records()))
    _, d = plan.unpack(plan.decode(z))
    assert conditioning(d)[0] == 4 and np.array_equal(d[:, 0], d[:, 3])
    sigma, _ = plan.calibrate(CAPS[-1])
    noisy_rank = [conditioning(plan.unpack(plan.decode(z + sigma*rng.normal(size=len(z))))[1])[0]
                  for _ in range(64)]
    print(f"exactly nested: noiseless rank 4/5, ideal-noisy full rank {noisy_rank.count(5)}/64")
    verify_likelihood(np.random.default_rng(442))


@dataclass
class Estimate:
    beta: np.ndarray | None
    theta: np.ndarray | None = None
    status: str = "ok"


def variance_fit(beta, d, r, repair):
    if beta is None:
        return Estimate(None, status="fixed Gram")
    raw = linear_fit(d, r)
    if raw is None:
        return Estimate(beta, status="rank")
    theta = constrained(d, r, raw) if repair else raw
    return Estimate(beta, theta, "ok" if theta is not None else "optimizer")


def intercept_counts(t, d):
    return 0 < d[0, 1] < t[-1, 0, 0]


def moment_fits(t, d, case, plan=None):
    beta = pooled(t[-1, :2, :2], t[-1, :2, 2])
    empty = Estimate(None, status="fixed Gram")
    if beta is None:
        return {method: empty for method in ("raw", "CLS", "WCLS")}, None
    if case.model == "intercept" and not intercept_counts(t, d):
        empty = Estimate(beta, status="count")
        return {method: empty for method in ("raw", "CLS", "WCLS")}, None
    r = residuals(t, beta)
    raw = variance_fit(beta, d, r, False)
    if raw.theta is None:
        return {method: raw for method in ("raw", "CLS", "WCLS")}, None
    cls = constrained(d, r, raw.theta)
    estimates = {"raw": raw, "CLS": Estimate(beta, cls, "ok" if cls is not None else "optimizer")}
    if plan is None or cls is None:
        estimates["WCLS"] = estimates["CLS"]
        return estimates, None

    jt, jd = equation_loadings(t, beta, cls, plan)
    j = jt+jd
    cov = j @ j.T
    eig, vec = np.linalg.eigh(cov)
    weight = (vec / np.sqrt(np.maximum(eig, max(eig[-1], 1.)*1e-8))).T
    wcls = constrained(d, r, raw.theta, weight)
    estimates["WCLS"] = Estimate(beta, wcls, "ok" if wcls is not None else "optimizer")
    # Variance decomposition in the worst-identified standardized parameter
    # direction, projected through the square system. Sigma cancels in shares.
    colnorm = np.linalg.norm(d, axis=0)
    left, _, right = np.linalg.svd(d/colnorm)
    a, b = left[:, -1] @ jt, left[:, -1] @ jd
    variance = max((a+b) @ (a+b), 1e-30)
    dominant = int(np.argmax(np.abs(right[-1])))
    return estimates, (dominant, a@a/variance, b@b/variance, 2*a@b/variance)


def correction_fit(t, d, a):
    beta = pooled(t[-1, :2, :2], t[-1, :2, 2])
    if beta is None:
        return Estimate(None, status="fixed Gram"), Estimate(None, status="fixed Gram")
    if not intercept_counts(t, d):
        empty = Estimate(beta, status="count")
        return empty, empty
    d_star = corrected(t, d, a)
    r = residuals(t, beta)
    return variance_fit(beta, d_star, r, False), variance_fit(beta, d_star, r, True)


def profile_fits(t, case):
    fits = {}
    for reml, repair in product((False, True), repeat=2):
        result, status = balanced(t, case.size, reml, repair)
        label = ("REML" if reml else "ML") + (" repair" if repair else "")
        fits[label] = Estimate(*result, status) if result else Estimate(None, status=status)
    return fits


def true_beta_diagnostic(t, d):
    # In a nonprivate diagnostic only, holds beta fixed at the generator truth.
    return Estimate(BETA, linear_fit(d, residuals(t, BETA)))


def pooled_fit(s):
    n, x, y, xx, xy = s
    beta = pooled(np.array([[n, x], [x, xx]]), np.array([y, xy]))
    return Estimate(beta, status="ok" if beta is not None else "fixed Gram")


def fits_for_draw(base, case, plan, pool, extra, oracle_a):
    t, d = plan.unpack(base)
    fits, noise = moment_fits(t, d, case, plan)
    fits["pooled"] = pooled_fit(pool)
    if case.model == "intercept":
        if case.size is not None:
            fits.update(profile_fits(t, case))
            fits["corrected raw"], fits["corrected CLS"] = correction_fit(t, d, case.size*t[0, :2, :2])
        else:
            fits["exact A raw (oracle)"], fits["exact A CLS (oracle)"] = correction_fit(t, d, oracle_a)
            for name, aug, logical in extra:
                ta, da = aug.unpack(logical)
                fits[name + " raw"], fits[name + " CLS"] = correction_fit(ta, da, aug.correction_statistic(logical, ta))
                fits[name + " naive CLS"] = moment_fits(ta, da, case)[0]["CLS"]
    return fits, noise, conditioning(d)


def numbers(values):
    return ",".join(f"{v:.4g}" for v in values)


def errors(estimates, truth):
    successful = [e for e in estimates if e is not None]
    if not successful:
        return "-"
    error = np.asarray(successful) - truth
    return numbers(error.mean(axis=0)) + " / " + numbers(np.sqrt((error**2).mean(axis=0)))


def covariance_loss(estimate, truth):
    error = estimate - truth
    squared = error @ error
    return math.sqrt(squared + (error[1]**2 if len(error) > 2 else 0))


def boundary(theta, tolerance=1e-7):
    return feasible(theta) and not feasible(theta - tolerance * (
        np.ones(2) if len(theta) == 2 else np.r_[1, 0, np.ones(len(theta)-2)]
    ), tol=0)


def summary(label, clusters, truth):
    estimates = [e for group in clusters for e in group]
    b = [e.beta for e in estimates if e.beta is not None]
    v = [e.theta for e in estimates if e.theta is not None]
    status = sorted(set(e.status for e in estimates) - {"ok"})
    statuses = ",".join(f"{s}:{sum(e.status == s for e in estimates)}" for s in status)
    if b:
        pred = math.sqrt(np.mean(np.sum((np.array(b) - BETA)**2, axis=1)))
    else:
        pred = math.nan
    if v:
        bad_diag = sum(np.min(e if len(e) == 2 else e[[0, *range(2, len(e))]]) < -1e-8 for e in v)
        indefinite = sum(not feasible(e) for e in v)
        bd = sum(boundary(e) for e in v)
        matrix = np.sqrt(np.mean([covariance_loss(e, truth)**2 for e in v]))
        cor = [e[1]/math.sqrt(e[0]*e[2]) for e in v
               if len(e) > 2 and feasible(e) and min(e[0], e[2]) > 1e-4]
        corr = f"{len(cor)}/{len(v)}:{np.mean(cor):.4g}" if cor else "-"
        constraints = f"{bad_diag}/{indefinite}/{bd}"
    else:
        matrix, corr, constraints = math.nan, "-", "-"
    print(f"{label:22} | {len(b)}/{len(v)}/{len(estimates)} | {errors(b, BETA)} | "
          f"{errors(v, truth)} | {pred:.5g} | {matrix:.5g} | {constraints} | {corr} | {statuses}")


def paired(label, first, second, target, loss, attr):
    differences = []
    pairs = 0
    for a, b in zip(first, second, strict=True):
        if len(b) == 1:
            b = b * len(a)
        if len(a) == 1:
            a = a * len(b)
        both = [(getattr(e, attr), getattr(f, attr)) for e, f in zip(a, b, strict=True)]
        values = [loss(x, target) - loss(y, target) for x, y in both if x is not None and y is not None]
        if values:
            differences.append(np.mean(values))
            pairs += len(values)
    if len(differences) > 1:
        mean, se = np.mean(differences), np.std(differences, ddof=1)/math.sqrt(len(differences))
        print(f"paired {label}: {mean:+.5g} ± {1.96*se:.3g} (95% MC, {len(differences)} samples/{pairs} pairs)")


def paired_theta_shift(label, first, second):
    def difference(x, y):
        return x - y

    # Use the same independent-sample clustering as the scalar losses.
    differences = []
    for a, b in zip(first, second, strict=True):
        if len(b) == 1:
            b = b * len(a)
        both = [difference(e.theta, f.theta) for e, f in zip(a, b, strict=True)
                if e.theta is not None and f.theta is not None]
        if both:
            differences.append(np.mean(both, axis=0))
    if len(differences) > 1:
        radius = 1.96*np.std(differences, ddof=1, axis=0)/math.sqrt(len(differences))
        print(f"paired theta shift {label}: {numbers(np.mean(differences, axis=0))} ± {numbers(radius)} "
              f"({len(differences)} samples)")


def report_case(case, truth, by_rho, noiseless, condition, noise, correction_error):
    print(f"\n{case.name}: model={case.model}, n={case.people}, size={case.size or '1–8'}, "
          f"weak={case.weak}, weak-x={case.weak_x}, layout={case.layout}, theta={numbers(truth)}")
    print("method | beta/theta/total | beta bias / RMSE | theta bias / RMSE | "
          "prediction RMSE | covariance RMSE | negative/indefinite/boundary | correlation support:mean | status")
    for label, clusters in noiseless.items():
        summary("nonprivate " + label, clusters, truth)
    rank, sv_condition = np.asarray(condition[None]).T
    print(f"nonprivate D rank={int(min(rank))}–{int(max(rank))}, "
          f"cond median={np.median(sv_condition):.3g}, >100={sum(sv_condition>100)}/{len(rank)}")

    cov_pairs = [("CLS", "raw"), ("WCLS", "CLS")]
    if case.model == "intercept":
        paired_theta_shift("fit beta", noiseless["raw"], noiseless["true beta"])
        paired_theta_shift("correct fitted beta", noiseless["corrected raw"], noiseless["raw"])
        if case.size is not None:
            cov_pairs += [("corrected CLS", "CLS"), ("REML", "CLS"), ("REML repair", "REML"), ("REML repair", "CLS")]
        else:
            cov_pairs += [(f"{name} CLS", "CLS") for name in ("weighted", "normalized")]
            cov_pairs += [("exact A CLS (oracle)", "CLS"), ("weighted CLS", "weighted naive CLS"),
                          ("normalized CLS", "normalized naive CLS")]
    for rho, methods in by_rho.items():
        print(f"ideal rho={rho}")
        for label, clusters in methods.items():
            summary(label, clusters, truth)
        rank, sv_condition = np.asarray(condition[rho]).T
        print(f"private D rank={int(min(rank))}–{int(max(rank))}, "
              f"cond median={np.median(sv_condition):.3g}, >100={sum(sv_condition>100)}/{len(rank)}")
        if noise[rho]:
            indexes, t, d, cross = np.asarray(noise[rho]).T
            print(f"weak direction dominant component frequencies={np.bincount(indexes.astype(int), minlength=len(truth))}; "
                  f"mean variance shares T/D/cross={numbers([t.mean(), d.mean(), cross.mean()])}")
        if correction_error[rho]:
            print("median relative A Frobenius error, normalized/weighted="
                  + numbers(np.median(correction_error[rho], axis=0)))
        paired("CLS minus pooled fixed-effect prediction", methods["CLS"], methods["pooled"],
               BETA, lambda x, y: np.linalg.norm(x-y), "beta")
        if "REML repair" in methods:
            paired("REML repair minus pooled prediction", methods["REML repair"], methods["pooled"],
                   BETA, lambda x, y: np.linalg.norm(x-y), "beta")
        for a, b in cov_pairs:
            paired(a + " minus " + b + " covariance error", methods[a], methods[b],
                   truth, covariance_loss, "theta")
        paired("raw ideal minus nonprivate raw covariance error", methods["raw"], noiseless["raw"],
               truth, covariance_loss, "theta")
        if case.model == "intercept":
            paired_theta_shift("add ideal noise", methods["raw"], noiseless["raw"])
            paired_theta_shift("enforce nonnegativity", methods["CLS"], methods["raw"])


def append_fits(storage, fits):
    for key, value in fits.items():
        storage.setdefault(key, []).append(value)


def study_case(case, plans, seed, ordinal, samples, draws):
    needed = [case.model, "pooled"]
    if case.size is None:
        needed += ["normalized", "weighted"]
    calibrated = {rho: {k: plans[k].calibrate(rho)[0] for k in needed} for rho in CAPS}
    condition = {rho: [] for rho in [None, *CAPS]}
    noise = {rho: [] for rho in CAPS}
    correction_error = {rho: [] for rho in CAPS}
    noiseless, by_rho = {}, {rho: {} for rho in CAPS}
    plan = plans[case.model]

    for i in range(samples):
        rng = np.random.default_rng(np.random.SeedSequence([seed, ordinal, i, 0]))
        ideal_rng = np.random.default_rng(np.random.SeedSequence([seed, ordinal, i, 1]))
        sample = simulate(case, rng)
        records = sample.records()
        encoded = {k: np.array(plans[k].tx(sample.records(weighted=True) if k == "weighted" else records))
                   for k in needed}
        t, d = plan.unpack(plan.decode(encoded[case.model]))
        condition[None].append(conditioning(d))
        plain, _ = moment_fits(t, d, case)
        del plain["WCLS"]
        plain["true beta"] = true_beta_diagnostic(t, d)
        if case.model == "intercept":
            a = sample.a() if case.size is None else case.size*t[0, :2, :2]
            plain["corrected raw"], plain["corrected CLS"] = correction_fit(t, d, a)
            if case.size is not None:
                fits = profile_fits(t, case)
                plain.update({k: fits[k] for k in ("ML", "REML")})
        append_fits(noiseless, {label: [fit] for label, fit in plain.items()})

        # Coupled standard draws across rho, distinct physical noise between
        # workloads, one draw reused by every postprocessing of its workload.
        steps = {k: ideal_rng.normal(size=(draws, len(encoded[k]))) for k in needed}
        for rho in CAPS:
            decoded = {k: [plans[k].decode(encoded[k]+calibrated[rho][k]*z) for z in steps[k]]
                       for k in needed}
            cluster = {}
            for j in range(draws):
                extra = [(k, plans[k], decoded[k][j]) for k in needed[2:]]
                if extra:
                    correction_error[rho].append([
                        np.linalg.norm(aug.correction_statistic(logical, aug.unpack(logical)[0]) - a)
                        / np.linalg.norm(a) for _, aug, logical in extra
                    ])
                fits, decomposition, cond = fits_for_draw(decoded[case.model][j], case, plan,
                    decoded["pooled"][j], extra, a if case.size is None else None)
                condition[rho].append(cond)
                if decomposition is not None:
                    noise[rho].append(decomposition)
                append_fits(cluster, fits)
            append_fits(by_rho[rho], cluster)

    report_case(case, sample.theta, by_rho, noiseless, condition, noise, correction_error)


def plans_for(max_people, row_cap, workloads):
    plans = {name: Plan(name if name in (*COMPONENTS, "pooled") else "intercept",
                        max_people, row_cap, None if name in (*COMPONENTS, "pooled") else name)
             for name in workloads}
    print(f"calibration: max_people={max_people}, max_rows/person={row_cap}")
    for name, plan in plans.items():
        checks = [plan.calibrate(rho) for rho in CAPS]
        print(f"{name:10} | width {plan.view.size}/{len(plan.view)}"
              f" | map(0) {float(plan.tx.map(0)):.9g} | map(1) {float(plan.tx.map(1)):.9g}"
              f" | sigma {numbers([scale for scale, _ in checks])} | check(1) pass/pass")
    return plans


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=32, help="independent samples per regular scenario")
    parser.add_argument("--large-samples", type=int, default=16, help="independent samples per 16,384-person scenario")
    parser.add_argument("--draws", type=int, default=2, help="ideal draws per sample and plan at each cap")
    parser.add_argument("--seed", type=int, default=251217)
    parser.add_argument("--case", choices=[case.name for case in CASES], action="append")
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    if min(args.samples, args.large_samples, args.draws) < 1:
        parser.error("sample and draw counts must be positive")

    start = time.perf_counter()
    cache = {}
    checks = plans_for(4096, 8, [*COMPONENTS, "pooled", "normalized", "weighted"])
    verify(checks)
    if not args.check_only:
        for j, case in enumerate(CASES):
            if args.case and case.name not in args.case:
                continue
            key = case.people, case.size or SIZE_CAP
            if key not in cache:
                group = [c for c in CASES if (c.people, c.size or SIZE_CAP) == key]
                work = list(dict.fromkeys([*(c.model for c in group), "pooled"]))
                if any(c.size is None for c in group):
                    work += ["normalized", "weighted"]
                cache[key] = checks if key == (4096, 8) else plans_for(*key, work)
            count = args.large_samples if case.people >= 16384 else args.samples
            study_case(case, cache[key], args.seed, j, count, args.draws)
    print(f"elapsed {time.perf_counter()-start:.1f} s; seed {args.seed}; "
          f"regular/large samples {args.samples}/{args.large_samples}; ideal draws/sample {args.draws}")


if __name__ == "__main__":
    main()
