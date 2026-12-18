"""Paired utility experiment: identical complete windows, joint vs equal-split zCDP."""
import argparse
import json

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
    budgets = [dp.PrivacyBudget(zCDP=(b,0.)) for b in (rho,rho/2,rho/2)]
    scales = [dp.binary_search_param(lambda scale: p.make_measurement(scale=scale),1,b)
              for p,b in zip(plans,budgets,strict=True)]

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
    metrics = {k:[[],[]] for k in ('joint','split')}
    for _ in range(trials):
        ga,gb = rng.normal(size=len(za)),rng.normal(size=len(zb))
        pairs = (fit(joint,z+scales[0]*np.r_[ga,gb]),
                 (fit(split[0],za+scales[1]*ga)[0],fit(split[1],zb+scales[2]*gb)[0]))
        for method,states in zip(metrics,pairs,strict=True):
            for i,s in enumerate(states):
                if s is None or s.rank_ != len(clean[i])-1 or s.fixed_status:
                    metrics[method][i].append(None)
                    continue
                beta = np.array([s.intercept_[0],*s.coef_[0]])
                error = beta-clean[i]
                metrics[method][i].append([np.linalg.norm(error),np.mean((test[i][:,:-1]@error)**2)**.5])
    print(json.dumps(dict(people=people,cap=cap,slots=slots,order=order,ragged=ragged,trials=trials,rho=rho,
        targets=list(map(len,train)),possible=[people*(slots-h) for h in (1,order)],
        width=list(map(len,(z,za,zb))),map1=[float(p.transformation.map(1)) for p in plans],scale=scales,
        clean_coefficient_error=[np.linalg.norm(a-b) for a,b in zip(clean,truth,strict=True)],
        clean_prediction_rmse=[np.mean((t[:,:-1]@a-t[:,-1])**2)**.5 for a,t in zip(clean,test,strict=True)],
        noise_results={method:[summarize(vals) for vals in result] for method,result in metrics.items()})))


def summarize(values):
    ok = [v for v in values if v is not None]
    return dict(failed=len(values)-len(ok),median_error=np.median(ok,axis=0).tolist() if ok else None)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trials',type=int,default=80)
    parser.add_argument('--rho',type=float,default=1.)
    args = parser.parse_args()
    for parameters in [(64,8,2,False),(192,12,3,False),(192,8,2,True),(512,12,3,True)]:
        simulate(*parameters,args.trials,args.rho)
