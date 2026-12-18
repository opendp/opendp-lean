"""Paired complete-window geometry, zCDP allocation and fixed public ridge audit."""
import argparse
import json
import math
from fractions import Fraction

import numpy as np
import opendp.prelude as dp


def simulate(people, cap, order, ragged, trials, rho):
    rng = np.random.default_rng(45691)
    slots = 2*cap if ragged else cap
    formulas = {'ar1': 'y ~ lag(y,1) + x', 'long': 'y ~ '+ ' + '.join(
        [*(f'lag(y,{i})' for i in range(1,order+1)), 'x'])}
    settings = dict(person='id',time='slot',slots=slots,max_units=people,max_rows_per_unit=cap,
                    bounds={'y':1.,'x':1.})
    joint = dp.LinearModel(formulas,**settings).plan()
    split = [dp.LinearModel(f,**settings).plan() for f in formulas.values()]
    plans = [joint,*split]
    maps = [p.transformation.map(1) for p in plans]
    proportional = maps[1]**2 / (maps[1]**2 + maps[2]**2)

    def calibrate(p, budget):
        b = float(budget)
        if Fraction(b) > budget:
            b = math.nextafter(b, 0.)
        return dp.binary_search_param(lambda scale: p.make_measurement(scale=scale),1,
                                      dp.PrivacyBudget(zCDP=(b,0.)))

    def allocate(short_share):
        return [calibrate(p, Fraction(rho)*share) for p,share in
                zip(split,(short_share,1-short_share),strict=True)]

    joint_scale = calibrate(joint,Fraction(rho))
    allocations = {name: allocate(share) for name,share in (
        ('split', Fraction(1,2)), ('proportional', proportional),
        ('long75', Fraction(1,4)), ('long90', Fraction(1,10)))}
    np.testing.assert_allclose(allocations['proportional'], joint_scale, rtol=1e-11, atol=0)
    # Each short/long block attains its coordinatewise endpoint simultaneously.
    witness = [[([t],[[1.],[1.]]) for t in range(cap)]]
    witness_norms = [np.linalg.norm(p.transformation(witness)) for p in plans]
    np.testing.assert_allclose(witness_norms, np.asarray(maps,dtype=float), rtol=1e-11, atol=0)
    # This restricted model has the SAME support as the long model; dropping
    # x does not change eligibility, because it is contemporaneous and bounded.
    restricted = formulas['long'].removesuffix(' + x')
    restricted_plan = dp.LinearModel(restricted,**settings).plan()
    shared = dp.LinearModel({'long':formulas['long'],'restricted':restricted},**settings).plan()
    assert shared.transformation(witness) == split[1].transformation(witness)
    assert shared.transformation.map(1) == maps[2]
    shared_split = math.hypot(float(maps[2]),float(restricted_plan.transformation.map(1)))/math.sqrt(2*rho)
    # With this unit decoder, the encoded SD is also each decoded entry's SD.
    ridge = {f'ridge{k}sd':dp.LinearModel(formulas,alpha=k*joint_scale,**settings).plan() for k in (1,4,16)}

    def data(n, sparse):
        rows, references = [], [[],[]]
        for _ in range(n):
            x = rng.uniform(-1,1,slots)
            y = rng.uniform(-.2,.2,slots)
            for t in range(2,slots):
                y[t] += .45*y[t-1] - .15*y[t-2] + .3*x[t]
            if sparse:
                ts = set(rng.choice(slots,cap,replace=False).tolist())
                # One duplicate invalidates the chosen occupied slot.
                dup = min(ts); ts.remove(dup); ts.remove(max(ts))
                occupied = [*sorted(ts),dup,dup]
            else:
                ts = set(range(slots)); occupied = sorted(ts)
            rows.append([([t],[[y[t]],[x[t]]]) for t in occupied])
            for h,ref in zip([1,order],references,strict=True):
                ref.extend([1.,*(y[t-j] for j in range(1,h+1)),x[t],y[t]]
                           for t in sorted(ts) if all(t-j in ts for j in range(1,h+1)))
        return rows,[np.asarray(r) for r in references]

    def fit(p, z):
        return p.fit_from_moments(p.moments_from_release(z))

    rows, train = data(people,ragged)
    _, test = data(512,False)
    z, za, zb = [np.array(p.transformation(rows)) for p in plans]
    np.testing.assert_array_equal(z,np.r_[za,zb])
    clean = [np.linalg.lstsq(a[:,:-1],a[:,-1],rcond=None)[0] for a in train]
    clean_states = fit(joint,z)
    for i,s in enumerate(clean_states):
        np.testing.assert_allclose(clean[i],[s.intercept_[0],*s.coef_[0]],atol=1e-12)
    truth = [[0,.45,.3],[0,.45,-.15,*([0]*(order-2)),.3]]
    np.testing.assert_array_equal(shared.transformation(rows),zb)
    shared_states = fit(shared,zb)
    assert shared_states[0] == fit(split[1],zb)[0]
    restricted_fit = fit(restricted_plan,restricted_plan.transformation(rows))[0]
    assert shared_states[1].rank_ == restricted_fit.rank_
    np.testing.assert_array_equal(shared_states[1].intercept_,restricted_fit.intercept_)
    np.testing.assert_array_equal(shared_states[1].coef_,restricted_fit.coef_)
    noise_view = joint.moments_from_release(z).noise.view
    assert all(len(row) == 1 and row[0][1] == 1 for row in noise_view.rows)
    metrics = {k:[[],[]] for k in ('joint',*allocations,*ridge)}
    deficient = {k:[0,0] for k in metrics}
    for _ in range(trials):
        ga,gb = rng.normal(size=len(za)),rng.normal(size=len(zb))
        draw = joint.moments_from_release(z+joint_scale*np.r_[ga,gb],scale=joint_scale)
        pairs = {'joint':joint.fit_from_moments(draw)}
        pairs.update({k:(fit(split[0],za+sa*ga)[0],fit(split[1],zb+sb*gb)[0])
                      for k,(sa,sb) in allocations.items()})
        pairs.update({k:p.fit_from_moments(draw) for k,p in ridge.items()})
        for method,states in pairs.items():
            for i,s in enumerate(states):
                bad_mass_or_solve = s is None or bool(s.fixed_status)
                rank_deficient = not bad_mass_or_solve and s.rank_ != len(clean[i])-1
                deficient[method][i] += int(rank_deficient)
                if bad_mass_or_solve or (rank_deficient and method not in ridge):
                    metrics[method][i].append(None)
                    continue
                beta = np.array([s.intercept_[0],*s.coef_[0]])
                error = beta-clean[i]
                x,y = test[i][:,:-1],test[i][:,-1]
                metrics[method][i].append([np.linalg.norm(error),np.mean((x@error)**2)**.5,
                                           np.mean((x@beta-y)**2)**.5])
    print(json.dumps(dict(people=people,cap=cap,slots=slots,order=order,ragged=ragged,trials=trials,rho=rho,
        targets=list(map(len,train)),possible=[people*(slots-h) for h in (1,order)],
        width=list(map(len,(z,za,zb))),map1=list(map(float,maps)),witness_norms=witness_norms,
        scale=[joint_scale,*allocations['split']],allocations=allocations,
        shared_window=dict(width=[len(zb),len(restricted_plan.transformation(witness))],
                           scale=[calibrate(shared,Fraction(rho)),shared_split]),
        clean_coefficient_error=[np.linalg.norm(a-b) for a,b in zip(clean,truth,strict=True)],
        clean_prediction_rmse=[np.mean((t[:,:-1]@a-t[:,-1])**2)**.5 for a,t in zip(clean,test,strict=True)],
        zero_prediction_rmse=[np.mean(t[:,-1]**2)**.5 for t in test],
        persistence_prediction_rmse=[np.mean((t[:,1]-t[:,-1])**2)**.5 for t in test],
        rank_deficient=deficient,
        noise_results={k:[summarize(v,b) for v,b in zip(result,metrics['joint'],strict=True)]
                       for k,result in metrics.items()})))


def summarize(values, baseline):
    ok = [v for v in values if v is not None]
    paired = [v[2]-b[2] for v,b in zip(values,baseline,strict=True) if v is not None and b is not None]
    return dict(failed=len(values)-len(ok),median_error=np.median(ok,axis=0).tolist() if ok else None,
                paired_n=len(paired),median_paired_prediction_delta=float(np.median(paired)) if paired else None)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials',type=int,default=80)
    parser.add_argument('--rho',type=float,default=1.)
    args = parser.parse_args()
    for parameters in [(64,8,2,False),(192,12,3,False),(192,8,2,True),(512,12,3,True)]:
        simulate(*parameters,args.trials,args.rho)
