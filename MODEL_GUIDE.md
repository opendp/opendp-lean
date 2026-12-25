# Fitting models privately: a usage guide

This guide shows how to fit regression models on private rows from Python and R. Every code
block runs as a test (`tests/python_model_guide.py` and `tests/r_guide.R`): the Python blocks
run in order in one session, and so do the R blocks. `MOMENTS.md` is the reference for the
pipeline, the formula grammar and the options. `TECHNICAL.md` covers the privacy machinery.

## How it works

You describe one or more equations over named columns. Each column has a public bound. Lean
compiles the equations into one vector of sums: the moments the fits need. Lean releases that
vector once, with Gaussian noise calibrated to your privacy loss and your contribution bounds.
Every fit, refit, prediction and test afterwards is postprocessing of that one release, so it
costs no further privacy.

## A first model

```python
import numpy as np
from opendp.model import Model

rng = np.random.default_rng(0)
n = 2000
rows = []
for i in range(n):
    x = rng.uniform(-1, 1)
    z = rng.uniform(-1, 1)
    rows.append({"x": x, "z": z, "y": 1 + 2 * x - z + 0.3 * rng.standard_normal()})

model = Model({"wage": "y ~ x + z"},
              columns={"x": 1, "z": 1, "y": 5},   # public bounds: |x| ≤ 1, |y| ≤ 5
              max_rows=n)                         # a public cap on the number of rows
bounds = [{"per_group": 1}]                       # each person contributes one row
fit = model.fit(rows, bounds=bounds, privacy_loss=("zCDP", 1.0))
print(fit["wage"].intercept, fit["wage"].coefficients)
assert abs(fit["wage"].coefficients["x"] - 2) < 0.5
dp_fit = model.fit(rows, bounds=bounds, privacy_loss=("approx_dp", (1.0, 1e-7)))   # (ε, δ)
assert dp_fit["wage"].ok
```

Values outside a column's bound are clamped to it before release. Choose bounds from public
knowledge, never from the private data. `privacy_loss` takes a measure and an allowance:
`("zCDP", ρ)` or `("approx_dp", (ε, δ))`. You can give `scale=` instead to set the
noise directly.

## Contribution bounds and keys

Bounds say how much one person can change the table: how many groups they touch and how many
rows per group. Key columns name the groups. A key is either `"equality"` (a group label) or
`"index"` (a time). Per-person bounds cost more noise than row bounds: a within or random-effects
fit needs many people.

```python
panel = []
for person in range(5000):
    effect = rng.normal(0, 0.5)
    for t in range(4):
        x = rng.uniform(-1, 1)
        panel.append({"id": person, "t": t, "x": x, "y": 1 + x + effect + 0.2 * rng.standard_normal()})

within = Model({"fe": "y ~ x + absorb(id)",       # person fixed effects
                "re": "y ~ x + (1 | id)"},        # a random intercept
               columns={"x": 1, "y": 5}, keys={"id": "equality", "t": "index"},
               max_rows=len(panel), response_gram=True)
person = [{"by": ["id"], "num_groups": 1, "per_group": 4}]   # one person, up to 4 rows
panel_fit = within.fit(panel, bounds=person, privacy_loss=("zCDP", 5.0))
assert abs(panel_fit["fe"].coefficients["x"] - 1) < 0.5
```

## Formulas

The grammar follows R and brms. Every term compiles to moments of bounded columns.

```python
rows_g = [dict(r, g="abc"[i % 3]) for i, r in enumerate(rows)]
formulas = Model({
    "factor":  "y ~ x + factor(g)",                  # public levels, R's contrasts
    "product": "y ~ x*z",                            # x + z + x:z
    "poly":    "y ~ poly(x, 2)",                     # raw powers x, x²
    "spline":  "y ~ bs(x, df = 5) + z",              # a B-spline basis on the bound of x
    "smooth":  "y ~ s(x, k = 8, sp = 1) + z",        # a P-spline with a public penalty
}, columns={"x": 1, "z": 1, "y": 5, "g": None},
   factors={"g": {"levels": ["a", "b", "c"]}}, max_rows=n)
many = formulas.fit(rows_g, bounds=bounds, scale=0.)  # scale 0: the exact moments, for checking
assert list(many["factor"].coefficients) == ["x", "factor(g)[b]", "factor(g)[c]"]
assert len(many["spline"].coefficients) == 6
```

A `scale` of 0 releases the moments without noise. Use it only on public or synthetic data,
to check a model.

Lags read earlier rows of a series (`series=(keys, time)`), `iv(d, z)` is two-stage least
squares, and `(1 + x | id)`, `(1 | a/b)` and `(x || id)` are random blocks. `MOMENTS.md`
lists the whole grammar.

## Options

Options go beside a formula, `(formula, {options})`, or apply to every equation as keyword
arguments.

```python
options = Model({
    "ridge": ("y ~ x + z", {"penalty": {"ridge": 2.0}}),
    "lasso": ("y ~ x + z", {"penalty": {"lasso": 0.05}}),
    "prior": ("y ~ x + z", {"prior": {"mean": 0, "sd": 1.0}}),        # Gaussian prior, posterior out
    "me":    ("y ~ me(x, 0.1) + z", {}),                               # x measured with error, sd 0.1
    "se":    ("y ~ x + z", {"standard_errors": True, "variances": True}),
}, columns={"x": 1, "z": 1, "y": 5}, max_rows=n)
opt = options.fit(rows, bounds=bounds, privacy_loss=("zCDP", 1.0))
print(opt["prior"].posterior["sd"])                  # posterior sds, the release's noise included
print(opt["se"].raw["standard_errors"])              # classical SEs plus the noise
```

- `clip={"radius": r}` fits on a design pulled into a ball, which lowers the sensitivity.
- `sigma="g"` fits one residual variance per level of a factor.
- `estimator=` selects another estimator on the same moments (`"scaler"`, `{"pca": k}`, `"lda"`
  and others).

## After the release

Everything below reuses the release.

```python
refit = opt.refit({"small": "y ~ x"})                # another equation on the same draw
assert refit["small"].ok

grid = [{"x": v, "z": 0.0, "y": 0.0} for v in (-1.0, 0.0, 1.0)]
print(opt.predict("se", grid))                       # predictions at public rows
predictions, errors = opt.effects("se", grid)        # with standard errors (sampling + noise)
estimate, se = opt.contrast("se", {"x": 1.0, "z": 1.0})        # a linear combination
test = opt.wald("se", [{"x": 1.0}, {"z": 1.0}])                # joint test that both are 0
print(estimate, se, test)
assert len(errors) == 3 and all(e > 0 for e in errors)
```

To plan a study, `model.preview(bounds=..., privacy_loss=...)` gives the noise of every
released sum, and approximate coefficient SEs at made-up rows, without touching the data.

## The same in R

```r
library(opendplean)
set.seed(0)
n <- 2000
d <- data.frame(x = runif(n, -1, 1), z = runif(n, -1, 1))
d$y <- 1 + 2 * d$x - d$z + 0.3 * rnorm(n)

model <- dp_model(list(wage = "y ~ x + z", spline = "y ~ bs(x, df = 5) + z"),
                  columns = c(x = 1, z = 1, y = 5), max_rows = n,
                  standard_errors = TRUE, variances = TRUE)
fit <- model_fit(model, d, list(list(per_group = 1)), privacy_loss = loss_of(rho = 1))
fit$wage$coefficients
stopifnot(abs(fit$wage$coefficients[["x"]] - 2) < 0.5)

grid <- data.frame(x = c(-1, 0, 1), z = 0, y = 0)
fit_predict(fit, "spline", grid)
eff <- fit_effects(fit, "wage", grid)                 # predictions and standard errors
fit_contrast(fit, "wage", c(x = 1, z = 1))
fit_wald(fit, "wage", list(c(x = 1), c(z = 1)))
refit <- fit_refit(fit, list(small = "y ~ x"))
stopifnot(refit$small$ok)
```

The R help pages (`?dp_model`, `?model_fit`, `?fit_effects`) list every argument.
