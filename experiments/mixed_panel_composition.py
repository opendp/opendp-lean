"""Fixed synthetic panel comparison at whole-person add/remove ρ=1.

See mixed_panel_composition.md for the command and interpretation.
"""

import argparse
import math
from fractions import Fraction

import numpy as np
import opendp.prelude as dp
from opendp._privacy import calibrate

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--gains', nargs='*', type=float, default=[], help='additional public pooled gains')
parser.add_argument('--draws', type=int, default=48)
parser.add_argument('--seed', type=int, default=32513)
parser.add_argument('--native', action='store_true',
                    help='sample through native Gaussian kernels instead of ideal NumPy perturbations')
args = parser.parse_args()
if args.draws < 1 or len(set(args.gains + [1.])) != len(args.gains) + 1:
    parser.error('use a positive draw count and distinct additional gains other than 1')

rng = np.random.default_rng(args.seed)
N = 1024
site_effect = rng.normal(0, .6, 16)
units = []
for _ in range(N):
    unit_effect = rng.normal(0,.4)
    rows = []
    for _ in range(rng.integers(2,9)):
        site = int(rng.integers(16))
        x = rng.uniform(-1,1)
        y = np.clip(.6*x + site_effect[site] + unit_effect + rng.normal(0,.35),-3,3)
        rows.append(([site],[[float(x)],[float(y)]]))
    units.append(rows)

options = dict(bounds={'x':1., 'y':3.},person='id',max_units=N,max_rows_per_unit=8,response_gram=True)
f = 'y ~ x + (1 | site)'
e = ('pooled','within','between')
plans = [dp.LinearModel(f,panel=e,**options).plan(),dp.LinearModel(f,**options).plan(),dp.LinearModel('y ~ x',panel=e,**options).plan()]
data = [units,units,[[([],r) for _,r in unit] for unit in units]]
raws = [np.array(p.transformation(r)) for p,r in zip(plans,data,strict=True)]
distances = (0, 1, 2)
maps = [[p.transformation.map(d) for d in distances] for p in plans]


def upper_root(q):
    """Return the least binary64 whose exact square covers q in this fixture."""
    s = math.sqrt(float(q))
    while Fraction(s)**2 < q:
        s = math.nextafter(s, math.inf)
    while s > 0 and Fraction(math.nextafter(s, 0.))**2 >= q:
        s = math.nextafter(s, 0.)
    return s


energy = [left**2 + right**2 for left, right in zip(*maps[1:], strict=True)]
print('width', list(map(len, raws)), 'direct sum', sum(map(len, raws[1:])))
print('maps at', distances, [[float(v) for v in m] for m in maps],
      'direct sum', [upper_root(q) for q in energy])


def calibrated(factory, distance, rho):
    candidates = {}
    def make(s):
        m = factory(scale=s)
        candidates[id(m)] = s
        return m
    budget = dp.PrivacyBudget(zCDP=(rho, 0.))
    measured = calibrate(make, distance, budget)
    s = candidates[id(measured)]
    assert measured.check(distance, budget)
    assert s == 0 or not factory(scale=math.nextafter(s, 0.)).check(distance, budget)
    return measured, s


def rational_upper_root(q):
    # Match the rational grid of Lean's momentSqrtUpper. This is an
    # outward radius for the concatenate of the two standalone encodings.
    den = q.denominator * 2**53
    lo = Fraction(math.isqrt(q.numerator * q.denominator * 2**106), den)
    return lo if lo**2 == q else lo + Fraction(1, den)


calibrated_plans = [calibrated(p.make_moment_measurement, 1, rho)
                    for p, rho in zip(plans, (1., .5, .5), strict=True)]
sig = [sigma for _, sigma in calibrated_plans]
direct = upper_root(energy[1] / 2)
if args.native:
    joined = np.concatenate(raws[1:]).tolist()
    d_sum = dp.vector_domain(dp.float_domain(), size=len(joined))
    radius = rational_upper_root(energy[1])
    assert radius**2 >= energy[1]
    def gaussian(*, scale):
        return dp.m.make_gaussian(d_sum, dp.l2_distance(Fraction), scale=scale)
    # The direct-sum mechanism is checked at the certified joint radius. Its
    # input here is public, precomputed moments, not a fused private carrier.
    gaussian_direct, direct = calibrated(gaussian, radius, 1.)
    print('sampler native; direct sum Gaussian over public concatenation, radius', float(radius))
else:
    print('sampler ideal NumPy; direct sum at exact squared component maps')
assert energy[1] / (2 * Fraction(direct)**2) <= 1
print('scales', sig, 'direct', direct)
def evaluate(p, draw, s):
    return p.fit_from_moments(p.moments_from_release(draw, scale=s))


def parameters(state):
    if state is None or state.variance_components.blocks is None:
        return [float('nan')]*2
    v = state.variance_components
    return [v.blocks['site']['(Intercept)', '(Intercept)'], v.residual]


truth = evaluate(plans[0], raws[0], 0)
reference = np.array(parameters(truth[0]))
separate = (*evaluate(plans[1], raws[1], 0), *evaluate(plans[2], raws[2], 0))
np.testing.assert_allclose([c.coef_[0][0] for c in separate], [c.coef_[0][0] for c in truth], rtol=1e-12)
np.testing.assert_allclose(parameters(separate[0]), reference, rtol=1e-12)
print('clean',[(x.coef_[0][0],None if x.variance_components is None else x.variance_components.status) for x in truth])
for mode,k,s in [('fused',0,sig[0]),('direct',2,direct),('split',2,sig[2])]:
    release = plans[k].moments_from_release(raws[k],scale=s)
    pv,wv,bv = (release.panel_moments(effect)[1].view for effect in e)
    u,v = [0,0,0,1,0,0],[1,0,0]
    def cov(a,i,b,j):
        return float(a.ideal_covariance(i,b,j,scale=s))
    # The packed residual T axis of this two-component, three-endpoint
    # layout starts at row 6; x² is entry 3 of that upper triangle.
    # Pooled panel x² is the same decoder row in the fused workload only.
    if mode == 'fused':
        mixed = release.noise.view
        x2 = [int(i == 9) for i in range(len(mixed.rows))]
        assert mixed.rows[9] == pv.rows[3]
        cross_model = cov(mixed, x2, pv, u)
    else:
        cross_model = 0.  # Disjoint physical blocks, including in the direct sum.
    print(mode, 'x2 variances', *[cov(a,i,a,i) for a,i in [(pv,u),(wv,v),(bv,u)]],
          'pooled-within x2 cov', cov(pv,u,wv,v), 'within-between x2 cov', cov(wv,v,bv,u),
          'mixed-pooled x2 cov', cross_model)
errs = {method: [] for method in ('fused','direct','split')}
statuses = {method: {} for method in errs}
variances = {method: [] for method in errs}

sweep = {}
for gain in args.gains:
    p = dp.LinearModel(f, panel=e, pooled_gain=gain, **options).plan()
    raw = np.array(p.transformation(units))
    measurement, sigma = calibrated(p.make_moment_measurement, 1, 1.)
    clean = evaluate(p, raw, 0)
    # Gains must leave the noiseless estimands unchanged on this fixture.
    assert raw.shape == raws[0].shape
    np.testing.assert_allclose([c.coef_[0][0] for c in clean], [c.coef_[0][0] for c in truth], rtol=1e-12)
    np.testing.assert_allclose(parameters(clean[0]), reference, rtol=1e-12)
    key = f'fused(gain={gain:g})'
    sweep[key] = (p, raw, sigma, measurement)
    errs[key], statuses[key], variances[key] = [], {}, []
    print(key, 'width', len(raw), 'scale', sigma, 'map(1)', float(p.transformation.map(1)))

for _ in range(args.draws):
    if args.native:
        fitted = [p.fit_from_moments(m(r)) for p, (m, _), r in zip(plans, calibrated_plans, data, strict=True)]
        fused, split = fitted[0], (*fitted[1], *fitted[2])
        direct_draw = gaussian_direct(joined)
        cut = len(raws[1])
        ds = (*evaluate(plans[1], direct_draw[:cut], direct), *evaluate(plans[2], direct_draw[cut:], direct))
        gains = [(key, p.fit_from_moments(m(units))) for key, (p, _, _, m) in sweep.items()]
    else:
        noise = [rng.normal(size=len(raw)) for raw in raws]
        fused = evaluate(plans[0],raws[0]+sig[0]*noise[0],sig[0])
        ds = tuple(e for p,z,g in zip(plans[1:],raws[1:],noise[1:],strict=True) for e in evaluate(p,z+direct*g,direct))
        split = tuple(e for p,z,g,s in zip(plans[1:],raws[1:],noise[1:],sig[1:],strict=True) for e in evaluate(p,z+s*g,s))
        gains = [(key, evaluate(p, raw + s*noise[0], s)) for key, (p, raw, s, _) in sweep.items()]
    comparisons = [('fused', fused), ('direct', ds), ('split', split), *gains]
    for mode, states in comparisons:
        c = states[0].variance_components.status if states[0] else 'unavailable'
        statuses[mode][c] = statuses[mode].get(c,0) + 1
        errs[mode].append([float('nan') if z is None else z.coef_[0][0] - baseline.coef_[0][0] for z,baseline in zip(states,truth,strict=True)])
        variances[mode].append(np.array(parameters(states[0]))-reference)
print('covariance',statuses)
for key, entries in errs.items():
    a = np.array(entries)
    v = np.array(variances[key])
    print(key,'availability',np.isfinite(a).sum(axis=0),'rmse',np.nanmean(a*a,axis=0)**.5,
          'median abs',np.nanmedian(np.abs(a),axis=0),'max abs',np.nanmax(np.abs(a),axis=0),
          'variance availability', np.isfinite(v).sum(axis=0),
          'variance rmse', np.nanmean(np.square(v), axis=0)**.5)
    if key in sweep and not args.native:
        base = np.array(errs['fused'])
        common = np.isfinite(a) & np.isfinite(base)
        print(key, 'paired slope n', common.sum(axis=0), 'paired rmse difference',
              np.nanmean(np.where(common, a*a, np.nan), axis=0)**.5 -
              np.nanmean(np.where(common, base*base, np.nan), axis=0)**.5)
