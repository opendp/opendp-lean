"""Fixed synthetic panel comparison at whole-person add/remove ρ=1.

See mixed_panel_composition.md for the command and interpretation.
"""

import math
from fractions import Fraction

import numpy as np
import opendp.prelude as dp
from opendp._privacy import calibrate

rng = np.random.default_rng(32513)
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
B = [float(p.transformation.map(1)) for p in plans]
print('width',list(map(len,raws)))
print('maps',[[float(p.transformation.map(d)) for d in (0,1,2)] for p in plans])

def scale(p,r,rho):
    m = calibrate(lambda s: p.make_moment_measurement(scale=s),1,dp.PrivacyBudget(zCDP=(rho,0.)))
    return m(r).noise.scale
sig = [scale(p,r,rho) for p,r,rho in zip(plans,data,(1.,.5,.5),strict=True)]
direct = math.hypot(B[1], B[2])/math.sqrt(2)
energy = sum(p.transformation.map(1)**2 for p in plans[1:])
while 2 * Fraction(direct)**2 < energy:
    direct = math.nextafter(direct, math.inf)
print('scales',sig, 'direct',direct)
def evaluate(p, draw, s):
    return p.fit_from_moments(p.moments_from_release(draw, scale=s))
truth = evaluate(plans[0],raws[0],0)
print('clean',[(x.coef_[0][0],None if x.variance_components is None else x.variance_components.status) for x in truth])
for mode,k,s in [('fused',0,sig[0]),('direct',2,direct),('split',2,sig[2])]:
    release = plans[k].moments_from_release(raws[k],scale=s)
    pv,wv,bv = (release.panel_moments(effect)[1].view for effect in e)
    u,v = [0,0,0,1,0,0],[1,0,0]
    def cov(a,i,b,j):
        return float(a.ideal_covariance(i,b,j,scale=s))
    print(mode,'x2 sd',*[math.sqrt(cov(a,i,a,i)) for a,i in [(pv,u),(wv,v),(bv,u)]],
          'pooled-within x2 cov',cov(pv,u,wv,v),'within-between x2 cov',cov(wv,v,bv,u))
errs = {method: [] for method in ('fused','direct','split')}
statuses = {method: {} for method in errs}
variances = {method: [] for method in errs}

def parameters(state):
    if state is None or state.variance_components.blocks is None:
        return [float('nan')]*2
    v = state.variance_components
    return [v.blocks['site']['(Intercept)', '(Intercept)'], v.residual]

reference = np.array(parameters(truth[0]))
for _ in range(48):
    noise = [rng.normal(size=len(raw)) for raw in raws]
    fused = evaluate(plans[0],raws[0]+sig[0]*noise[0],sig[0])
    ds = tuple(e for p,z,g in zip(plans[1:],raws[1:],noise[1:],strict=True) for e in evaluate(p,z+direct*g,direct))
    split = tuple(e for p,z,g,s in zip(plans[1:],raws[1:],noise[1:],sig[1:],strict=True) for e in evaluate(p,z+s*g,s))
    for mode, states in [('fused',fused),('direct',ds),('split',split)]:
        c = states[0].variance_components.status if states[0] else 'unavailable'
        statuses[mode][c] = statuses[mode].get(c,0) + 1
        errs[mode].append([float('nan') if z is None else z.coef_[0][0] - baseline.coef_[0][0] for z,baseline in zip(states,truth,strict=True)])
        variances[mode].append(np.array(parameters(states[0]))-reference)
print('covariance',statuses)
for key, entries in errs.items():
    a = np.array(entries)
    print(key,'availability',np.isfinite(a).sum(axis=0),'rmse',np.nanmean(a*a,axis=0)**.5,
          'median abs',np.nanmedian(np.abs(a),axis=0),'max abs',np.nanmax(np.abs(a),axis=0),
          'variance rmse', np.nanmean(np.square(variances[key]), axis=0)**.5)
