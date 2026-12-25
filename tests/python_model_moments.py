"""Estimators from released moments (experiments/improvements.md, item 7):
covariance, graphical lasso, factor analysis, class estimators and
estimators of several outputs, each against scikit-learn or numpy on an
exact release (scale 0)."""
import numpy as np
from sklearn.covariance import EmpiricalCovariance, GraphicalLasso, ShrunkCovariance
from sklearn.cross_decomposition import PLSRegression
from sklearn.decomposition import FactorAnalysis
from sklearn.discriminant_analysis import LinearDiscriminantAnalysis, QuadraticDiscriminantAnalysis
from sklearn.linear_model import MultiTaskElasticNet, MultiTaskLasso
from sklearn.naive_bayes import GaussianNB
from sklearn.neighbors import NearestCentroid

from python_model import *
from opendp.model import Model

rng = np.random.default_rng(7)
N = 60
LABELS = ["A", "B", "C"]
G = np.array([i % 3 for i in range(N)])
# class-dependent means and spreads, so every class estimator has signal
X = rng.normal(size=(N, 3)) * (1 + 0.3 * G[:, None]) + np.array([[0., 0., 0.], [1., -.5, .2], [-.8, .6, 1.]])[G]
X = np.clip(np.round(X, 3), -2.9, 2.9)
B = np.array([[1., -.5], [.3, .8], [-.6, .2]])
Y = np.clip(np.round(X @ B + np.array([.5, -1.]) + .3 * rng.normal(size=(N, 2)), 3), -9.9, 9.9)

XN = ["x0", "x1", "x2"]
COLUMNS = {"x0": 3., "x1": 3., "x2": 3., "y0": 10., "y1": 10., "g": None}
FACTORS = {"g": {"levels": LABELS, "reference": "A"}}
ROWS = [dict(x0=a, x1=b, x2=c, y0=u, y1=v, g=LABELS[k]) for (a, b, c), (u, v), k in zip(X, Y, G)]


def fit(estimator, formula="x0 ~ x0 + x1 + x2"):
    model = Model({"m": (formula, {"estimator": estimator})}, columns=COLUMNS, factors=FACTORS, max_rows=N)
    f = exact(model, ROWS)["m"]
    check(f"{estimator} fits", f.ok, f.error)
    return f


def section_covariance():
    f = fit({"covariance": 0})
    ref = EmpiricalCovariance().fit(X)
    check("empirical covariance = sklearn", close(f.covariance, ref.covariance_, 1e-12), (f.covariance, ref.covariance_))
    check("... location", close(f.location, ref.location_, 1e-12))
    check("... precision", close(f.precision, ref.precision_, 1e-9))
    f = fit({"covariance": 0.2})
    ref = ShrunkCovariance(shrinkage=.2).fit(X)
    check("shrunk covariance (0.2) = sklearn", close(f.covariance, ref.covariance_, 1e-12))
    check("... precision", close(f.precision, ref.precision_, 1e-9))
    check("a shrinkage above 1 is refused", raises(lambda: fit({"covariance": 1.5})))
    f = fit({"graphical_lasso": 0.1})
    ref = GraphicalLasso(alpha=.1, tol=1e-12, enet_tol=1e-14, max_iter=1000).fit(X)
    check("graphical lasso (0.1) = sklearn: covariance", close(f.covariance, ref.covariance_, 1e-6),
          (f.covariance, ref.covariance_))
    check("... precision", close(f.precision, ref.precision_, 1e-5), (f.precision, ref.precision_))


def section_factor_analysis():
    f = fit({"factor_analysis": 1})
    ref = FactorAnalysis(n_components=1, svd_method="lapack").fit(X)
    W, R = np.array(f.components), ref.components_
    sign = np.sign(W[0] @ R[0])
    check("factor analysis = sklearn: components up to sign", close(sign * W, R, 1e-6), (W, R))
    check("... noise variances", close(f.noise_variance, ref.noise_variance_, 1e-6), (f.noise_variance, ref.noise_variance_))
    check("... mean", close(f.mean, ref.mean_, 1e-12))


def section_classes():
    y = np.array(LABELS)[G]
    f = fit({"lda": "g"})
    ref = LinearDiscriminantAnalysis(solver="lsqr").fit(X, y)
    check("LDA: classes in level order", [c.split("[")[1].rstrip("]") for c in f.classes] == LABELS, f.classes)
    check("LDA = sklearn (lsqr): priors", close(f.priors, ref.priors_, 1e-12))
    check("... means", close(f.means, ref.means_, 1e-12))
    check("... pooled covariance", close(f.covariance, ref.covariance_, 1e-12), (f.covariance, ref.covariance_))
    check("... coefficients", close(f.coefficients, ref.coef_, 1e-9), (f.coefficients, ref.coef_))
    check("... intercepts", close(f.intercept, ref.intercept_, 1e-9), (f.intercept, ref.intercept_))
    f = fit({"qda": "g"})
    ref = QuadraticDiscriminantAnalysis(store_covariance=True).fit(X, y)
    check("QDA = sklearn: per-class covariances", close(f.covariances, ref.covariance_, 1e-12))
    check("... means and priors", close(f.means, ref.means_, 1e-12) and close(f.priors, ref.priors_, 1e-12))
    f = fit({"naive_bayes": "g"})
    ref = GaussianNB().fit(X, y)
    check("Gaussian naive Bayes = sklearn: variances", close(f.variances, ref.var_, 1e-12), (f.variances, ref.var_))
    check("... means and priors", close(f.means, ref.theta_, 1e-12) and close(f.priors, ref.class_prior_, 1e-12))
    f = fit({"centroid": "g"})
    ref = NearestCentroid().fit(X, y)
    check("nearest centroid = sklearn", close(f.means, ref.centroids_, 1e-12))
    check("an unknown factor is refused", raises(lambda: fit({"lda": "h"})))
    # The class reads are the Gram within each listed level; the reference
    # level is the pooled Gram less the others, so the release holds one
    # Gram per level and no more.
    def count(estimator):
        model = Model({"m": ("x0 ~ x0 + x1 + x2", {"estimator": estimator})}, columns=COLUMNS, factors=FACTORS,
                      max_rows=N)
        return len(model.preview(scale=1.)["statistics"]["m"])
    check("LDA reads one Gram per class (the reference by difference)",
          count({"lda": "g"}) == 3 * count({"covariance": 0}), (count({"lda": "g"}), count({"covariance": 0})))


def centered():
    xm, ym = X.mean(0), Y.mean(0)
    Xc, Yc = X - xm, Y - ym
    return xm, ym, Xc.T @ Xc / N, Xc.T @ Yc / N, Yc.T @ Yc / N


def section_outputs():
    formula = "y0 + y1 ~ x0 + x1 + x2"
    f = fit({"pls": 2}, formula)
    ref = PLSRegression(n_components=2, scale=False, tol=1e-14, max_iter=10000).fit(X, Y)
    check("PLS (2) = sklearn (scale=False): coefficients", close(f.coefficients, ref.coef_, 1e-8),
          (f.coefficients, ref.coef_))
    check("... predictions", close(X @ np.array(f.coefficients).T + f.intercept, ref.predict(X), 1e-8))
    f = fit({"pls": 3}, formula)
    ols = np.linalg.lstsq(np.c_[np.ones(N), X], Y, rcond=None)[0]
    check("PLS with every component = least squares", close(f.coefficients, ols[1:].T, 1e-9))
    f = fit({"multitask": [.1, .5]}, formula)
    ref = MultiTaskElasticNet(alpha=.1, l1_ratio=.5, tol=1e-14, max_iter=100000).fit(X, Y)
    check("multi-task elastic net = sklearn", close(f.coefficients, ref.coef_, 1e-8), (f.coefficients, ref.coef_))
    check("... intercepts", close(f.intercept, ref.intercept_, 1e-8))
    f = fit({"multitask": [.3, 1]}, formula)
    ref = MultiTaskLasso(alpha=.3, tol=1e-14, max_iter=100000).fit(X, Y)
    check("multi-task lasso = sklearn", close(f.coefficients, ref.coef_, 1e-8), (f.coefficients, ref.coef_))
    xm, ym, Cxx, Cxy, Cyy = centered()
    f = fit({"reduced_rank": 1}, formula)
    Bo = np.linalg.solve(Cxx, Cxy)
    w, V = np.linalg.eigh(Bo.T @ Cxx @ Bo)
    v = V[:, -1:]
    Br = Bo @ v @ v.T
    check("reduced rank (1) = numpy", close(f.coefficients, Br.T, 1e-9), (f.coefficients, Br.T))
    check("... intercepts", close(f.intercept, ym - xm @ Br, 1e-9))
    f = fit({"cca": 2}, formula)
    rho = np.sqrt(np.sort(np.linalg.eigvals(np.linalg.solve(Cxx, Cxy) @ np.linalg.solve(Cyy, Cxy.T)).real)[::-1][:2])
    check("CCA (2): canonical correlations = numpy", close(f.correlations, rho, 1e-9), (f.correlations, rho))
    a, b = np.array(f.x_weights), np.array(f.y_weights)
    check("... the weights give unit-variance scores with those correlations",
          close(np.diag(a @ Cxx @ a.T), [1, 1], 1e-9) and close(np.diag(b @ Cyy @ b.T), [1, 1], 1e-9) and
          close(np.diag(a @ Cxy @ b.T), rho, 1e-9))
    check("an estimator of several outputs cannot regress a response on itself",
          raises(lambda: fit({"pls": 1}, "y0 + y1 ~ x0 + y0")))


def section_var():
    """A vector autoregression is least squares with several responses and
    lagged terms; it needs no estimator of its own."""
    T = 12
    rows, z = [], np.array([.5, -.3])
    for t in range(T):
        rows.append(dict(t=t, a=float(round(z[0], 3)), b=float(round(z[1], 3))))
        z = np.array([[.6, .2], [-.3, .5]]) @ z + np.array([.1 * ((-1) ** t), .05 * (t % 3 - 1)])
    rows = [dict(r, id=0, t=int(r["t"])) for r in rows]
    model = Model({"var": "a + b ~ lag(a, 1) + lag(b, 1)"}, columns={"a": 3., "b": 3.},
                  keys={"id": "equality", "t": "index"}, series=(["id"], "t"), max_rows=T,
                  invariants=[{"by": ["t"], "key_range": [T]}, {"by": ["id"], "max_length": T}])
    f = exact(model, rows)["var"]
    A = np.array([[r["a"], r["b"]] for r in rows])
    ols = np.linalg.lstsq(np.c_[np.ones(T - 1), A[:-1]], A[1:], rcond=None)[0]
    st = f.states[0]
    check("VAR(1) = least squares on the lagged rows", close(st["coefficients"], ols[1:].T, 1e-9) and
          close(st["intercept"], ols[0], 1e-9), (st, ols))
