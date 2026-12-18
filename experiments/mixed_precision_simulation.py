#!/usr/bin/env python3
"""Public paired utility/precision audit. No private quantities select an encoding."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement
from types import SimpleNamespace

import numpy as np
import opendp.prelude as dp
from opendp._backend import _compile_shared_pair_views
from opendp._privacy import calibrate
from opendp.fitting import _mixed_fit_plan

from mixed_regression_simulation import constrained_reference, generate, mixed_components, scale

FORMULA = 'y ~ x+t+(1+t | id)+(1 | site)'
COMPONENTS = [('unit', [(1, [], [])]), ('unit', [(1, [1], []), (1, [], [1])]),
              ('unit', [(1, [1], [1])]), (0, [(1, [], [])]), ('row', [(1, [], [])])]
BETA = np.array([.2, .4, -.3])
NAMES = ('person', 'cross', 'slope', 'site', 'residual', 'lag')


def raw_scale(tx, rho):
    def candidate(s):
        m = tx >> dp.m.then_gaussian(scale=s)
        return SimpleNamespace(check=m.check, scale=s)
    return calibrate(candidate, 1, dp.PrivacyBudget(zCDP=(rho, 0.))).scale


def decoder(view):
    out = np.zeros((len(view.rows), view.size))
    for k, row in enumerate(view.rows):
        for j, c in row:
            out[k,j] += float(c)
    return out


def fixed(state):
    return np.r_[state.intercept_[0], state.coef_[0]]


def solve(plan, raw, sigma):
    return plan.fit_from_moments(plan.moments_from_release(raw, scale=sigma))[0]


def add_noise(plan, raw, sigma, z, gain=1.):
    return solve(plan, raw*gain + z*sigma, sigma)


def sd(values):
    return [round(float(x),4) for x in np.sqrt(np.sum(values**2,axis=1))]


def investigate(t, d, c, decoder_d, sigma, cutoff=True):
    """Independent D screen and reference objective on synthetic substitutions."""
    norms = np.linalg.norm(d,axis=0)
    if np.any(norms == 0):
        return 'D_rank', None
    _, s, vt = np.linalg.svd(d/norms)
    if s[-1]**2 <= s[0]**2*len(s)/2**46:
        return 'D_rank', None
    ratio = sigma*np.linalg.norm(np.einsum('abj,b->aj',decoder_d,vt[-1]/norms))/s[-1]
    if cutoff and ratio >= 1:
        return 'D_noise', None
    theta = constrained_reference(d,c@t@c)
    return ('reference_failed' if theta is None else 'available'), theta


def interval(x, rng):
    means = np.mean(x[rng.integers(len(x),size=(500,len(x)))],axis=1)
    return np.round(np.quantile(means,[.025,.975]),4).tolist()


def run(n, imbalance, crossing, span, h, rho, trials, seed, bound, audit, direct, output):
    lag = h != 0
    q = 5+lag
    identity = 4
    settings = dict(person='id', bounds=dict(x=1.,t=bound,y=3.), max_units=n, max_rows_per_unit=4)
    calendar = dict(time='slot', slots=4, residual_covariance='lag_one') if lag else {}
    current, priority = (dp.LinearModel(FORMULA, pooled_gain=k, **settings, **calendar).plan() for k in (1.,10.))
    pooled = dp.LinearModel('y ~ x+t', **settings).plan()
    domain = current.transformation.input_domain
    w = [[],[0],[1],[2]]
    covariance = {'covariance': (w, COMPONENTS + ([('lag_one', [(1, [], [])])] if lag else []))}
    basis, (view,), profile = _compile_shared_pair_views(domain, [covariance], profile=True)
    a = decoder(view)
    assert np.allclose([float(current.transformation.map(i)) for i in (0,1,2)], [float(basis.map(i)) for i in (0,1,2)])
    positions = np.array([16*identity+4*i+j for i,j in combinations_with_replacement(range(4),2) if (i,j)!=(3,3)])
    g = a[positions]
    assert (np.count_nonzero(g,axis=1)==1).all()
    p = np.flatnonzero(np.any(g!=0,axis=0))
    priority_gain = np.ones(view.size); priority_gain[p] = 10
    assert np.array_equal(decoder(priority.moments_from_release(np.zeros(view.size)).noise.view),a/priority_gain)
    magnitudes = np.ones(view.size)
    eq_width = 0
    for ids, energy, allowance, mags in profile:
        if mags:
            magnitudes[ids] = mags
            eq_width += len(ids)
    assert set(range(eq_width)) == {i for ids,_,_,mags in profile if mags for i in ids}
    # Equalize public product magnitudes (capped by a fixed public interval),
    # while retaining the same 10x priority on the normal-equation support.
    aware_gain = priority_gain / np.clip(magnitudes,.05,20.)
    model = dp.LinearModel(FORMULA, **settings, **calendar)
    def fitted(gain):
        return _mixed_fit_plan(model,domain,dp.symmetric_distance(),model._random_blocks(),physical_gains=gain[:eq_width])
    aware = fitted(aware_gain)
    p_only, pv, p_profile = _compile_shared_pair_views(domain,
        [{'reduce': [('row','all',w[i],w[j],1)]} for i,j in combinations_with_replacement(range(4),2) if (i,j)!=(3,3)],
        profile=True)
    pdense = np.vstack([decoder(v) for v in pv])
    # The small P-only basis may reorder columns: map its physical values
    # back to exactly the same P coordinates before adding precisions.
    pinv = np.linalg.solve(g[:,p],pdense)
    assert np.array_equal(pinv@pinv.T,np.eye(len(p)))
    s0, sp, sb, sh, sl, sf = (scale(pl,r) for pl,r in ((current,rho),(priority,rho),(aware,rho),
                                                        (current,rho/2),(pooled,rho),(pooled,rho/2)))
    sq = raw_scale(p_only,rho/2)
    scombined = 1/np.hypot(1/sh,1/sq)
    combined_gain = np.ones(view.size); combined_gain[p] = sh/scombined
    combined = fitted(combined_gain)
    rng = np.random.default_rng(seed)
    truth = np.array([.25,.08,.16,.09,.5,h][:q])
    errors = {name: [] for name in ('current','priority','bound_aware','pooled_only','split','combined','no_noise')}
    cov = {name: np.full((trials,q),np.nan) for name in (*errors,'oracle') if name!='pooled_only'}
    status = {name: Counter() for name in errors}
    conditions = {name: [] for name in cov}
    noise_ratios = {name: [] for name in cov}
    stages = Counter()
    dview = a[16*q:].reshape(q,q,-1)
    print(f'n={n} imbalance={imbalance} crossing={crossing} span={span} h={h} rho={rho} bound={bound} seed={seed} trials={trials}')
    print('width and scales', view.size, len(p), s0, sp, sb, sh, sq, sl, sf, 'effective split P gain',sh/scombined)
    print('maps', {name:[float(tx.map(i)) for i in (0,1,2)] for name,tx in
                   [('current',basis),('priority',priority.transformation),('aware',aware.transformation),('P only',p_only)]})
    crossed = [ids for ids,_,_,_ in profile if set(ids)&set(p) and set(ids)-set(p)]
    ep = sum(e for ids,e,_,_ in profile if set(ids) <= set(p))
    eh = sum(e for ids,e,_,_ in profile if not set(ids)&set(p))
    print('insertion energy P/H',float(ep),float(eh),'straddling blocks',crossed,
          'P-only energy',float(sum(x[1] for x in p_profile)),
          'ideal split gain',None if crossed else np.sqrt(1+float(ep+eh)/float(ep)))
    if not lag:
        uniform = fitted(np.full(view.size,2.))
        print('uniform gain 2, decoded SD',scale(uniform,rho)/2,'equivalent to',s0)
    else:
        print('uniform global gain benchmark: ideal decoded covariance unchanged')
    print('logical SD (A/b, response square, all T range, all D range)', {name:
          (sd(a[positions]*factor),sd(a[[16*identity+15]]*factor),
           np.round([np.min(s),np.max(s)],4).tolist(),np.round([np.min(t),np.max(t)],4).tolist())
          for name,factor in [('current',s0),('priority',sp/priority_gain),('aware',sb/aware_gain)]
          for s,t in [(np.linalg.norm(a[:16*q]*factor,axis=1),np.linalg.norm(a[16*q:]*factor,axis=1))]})
    if audit:
        family = [range(g,g+16) for g in range(0,16*q,16)] + [range(16*q,16*q+q*q)]
        for gain in (priority_gain, aware_gain):
            _, _, scaled_profile = _compile_shared_pair_views(domain,[covariance],gains=gain[:eq_width],profile=True)
            print('scaled audit (coordinates, energy, squared per-coordinate allowance)',
                  [(ids,float(energy),float(err)) for ids,energy,err,_ in scaled_profile])
        for ids, energy, err, _ in profile:
            print('audit',ids,'energy',float(energy),'coordinate allowance',np.sqrt(float(err)),
                  'support', {j: np.flatnonzero(a[:,j]).tolist() for j in ids},
                  'roles', ['A/b' if j in p else 'response_square' if a[16*identity+15,j] else 'other' for j in ids],
                  'family sizes',[int(np.count_nonzero(a[np.ix_(r,ids)])) for r in family],
                  'physical scales',[s0,sp,sb],'gains',[aware_gain[j].item() for j in ids])
    for trial in range(trials):
        people = generate(rng,n,imbalance,crossing,span,h)
        carrier = [[([slot,key] if lag else [key],row) for slot,key,row in u] for u in people]
        raw = np.asarray(current.transformation(carrier))
        pooled_raw = np.asarray(pooled.transformation([[([],row) for _,_,row in u] for u in people]))
        if trial == 0:
            np.testing.assert_allclose(pinv@p_only(carrier),raw[p],atol=1e-10)
            for plan,gain in ((priority,priority_gain),(aware,aware_gain),(combined,combined_gain)):
                np.testing.assert_allclose(plan.transformation(carrier),raw*gain,atol=1e-10)
        z, zpure, zind = (rng.standard_normal(i) for i in (len(raw),len(pooled_raw),len(p)))
        mix_noise = sh*z
        mix_noise[p] = (scombined/sh)**2 * mix_noise[p] + (scombined/sq)**2 * sq*(pinv@zind)
        independent = solve(pooled, pooled_raw+sf*zpure, sf)
        p_raw = np.asarray(priority.transformation(carrier)) if direct else raw*priority_gain
        b_raw = np.asarray(aware.transformation(carrier)) if direct else raw*aware_gain
        out = {'current': (add_noise(current,raw,s0,z),None),
               'priority': (add_noise(priority,p_raw,sp,z),None),
               'bound_aware': (add_noise(aware,b_raw,sb,z),None),
               'pooled_only': (solve(pooled,pooled_raw+sl*zpure,sl),None),
               'split': (add_noise(current,raw,sh,z),independent),
               'combined': (solve(combined,(raw+mix_noise)*combined_gain,sh),None),
               'no_noise': (solve(current,raw,0),None)}
        for name,(state,predictor) in out.items():
            if state is not None and (predictor or state) is not None:
                delta = fixed(predictor or state)-BETA
                errors[name].append(np.linalg.norm(delta*np.array([1.,1/np.sqrt(3),span/np.sqrt(3)])))
                v = state.variance_components
                if v is not None:
                    for flag in state.fixed_status:
                        status[name][flag+'_seen'] += 1
                    status[name][v.status] += 1
                    if v.condition is not None:
                        conditions[name].append(v.condition)
                    if v.noise_ratio is not None:
                        noise_ratios[name].append(v.noise_ratio)
                    if v.blocks is not None:
                        cov[name][trial] = list(mixed_components(v).values())-truth
                else:
                    status[name]['full_rank' if state.rank_ == 2 else 'fixed_rank'] += 1
            else:
                errors[name].append(np.nan)
                status[name]['fixed_unavailable'] += 1
        clean, noisy = (a@v for v in (raw,raw+s0*z))
        t0,t1 = (v[:16*q].reshape(q,4,4) for v in (clean,noisy))
        d0,d1 = (v[16*q:].reshape(q,q) for v in (clean,noisy))
        c = np.r_[-BETA,1.]
        oracle_status, oracle = investigate(t0,d0,c,dview,0)
        stages['oracle',oracle_status] += 1
        if oracle is not None:
            cov['oracle'][trial] = oracle-truth
        patched = raw+s0*z; patched[p] = raw[p]
        clean_ab = solve(current,patched,s0)
        stages['clean A,b',clean_ab.variance_components.status] += 1
        for name,t,d,sigma in [('true beta',t1,d1,s0),('true beta + clean T',t0,d1,s0),
                               ('true beta + clean D',t1,d0,0.)]:
            flag, estimate = investigate(t,d,c,dview,sigma)
            stages[name,flag] += 1
            if estimate is not None:
                stages[name,'squared_error_sum'] += float(np.sum((estimate-truth)**2))
    boot = np.random.default_rng(71)
    baseline = np.array(errors['current'])
    for name, record in errors.items():
        e = np.array(record)
        paired = np.isfinite(e) & np.isfinite(baseline)
        finite = e[np.isfinite(e)]
        print(name,dict(status[name]),'prediction n/median/p90/RMSE',len(finite),
              np.round([*np.quantile(finite,[.5,.9]),np.sqrt(np.mean(finite**2))],4).tolist(),
              'paired mean delta 95% CI',interval((e-baseline)[paired],boot))
    for name, residual in cov.items():
        ok = np.isfinite(residual[:,0]); r = residual[ok]
        shared = ok & np.isfinite(cov['current'][:,0])
        paired = np.mean((residual[shared]**2 - cov['current'][shared]**2),axis=1)
        print('cov',name,'n',len(r),'mean condition',np.mean(conditions[name]) if conditions[name] else None,
              'median weak-direction noise ratio',np.median(noise_ratios[name]) if noise_ratios[name] else None,
              'bias/RMSE',np.round(np.array([r.mean(axis=0),np.sqrt(np.mean(r**2,axis=0))]),4).tolist() if len(r) else None,
              'shared n',int(shared.sum()),'shared RMSE',np.round(np.sqrt(np.mean(residual[shared]**2,axis=0)),4).tolist() if shared.any() else None,
              'shared mean squared error delta 95% CI',interval(paired,boot) if len(paired)>1 else None)
    print('substitution stages',dict(stages),flush=True)
    if output:
        np.savez(output, **{f'prediction_{k}': v for k,v in errors.items()},
                 **{f'covariance_{k}': v for k,v in cov.items()})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials', type=int, default=32)
    parser.add_argument('--seed', type=int, default=16815)
    parser.add_argument('--person-count', type=int)
    parser.add_argument('--rho', type=float, default=1.)
    parser.add_argument('--scenario', choices=['balanced','ragged','slope','crossing','imbalance','tight'],default='balanced')
    parser.add_argument('--audit', action='store_true')
    parser.add_argument('--direct', action='store_true',help='Run each candidate native encoder on every trial')
    parser.add_argument('--output', help='Save per-trial errors as NPZ for paired comparisons across builds')
    args = parser.parse_args()
    config = {'balanced': (24,False,False,1.,0.,1.), 'ragged': (96,True,True,.3,.1,1.),
              'slope': (96,True,True,1.,.1,1.), 'crossing': (96,True,False,.3,.1,1.),
              'imbalance': (96,False,True,.3,.1,1.), 'tight': (96,True,True,.3,.1,.3)}
    n,b,c,t,h,bound = config[args.scenario]
    run(args.person_count or n,b,c,t,h,args.rho,args.trials,args.seed,bound,args.audit,args.direct,args.output)
