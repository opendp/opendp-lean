"""Public bounded simulation, not a CI test or an inference guarantee.

Run with Python bindings and OPENDP_LEAN_LIBRARY set. Calibration uses the
native certificate; utility uses seeded ideal Gaussian draws on its physical
coordinates to separate sampling/plug-in error from noise in paired trials.
"""
import argparse
import math
from collections import Counter, defaultdict
from types import SimpleNamespace

import numpy as np
import opendp.prelude as dp
from opendp._privacy import calibrate
from scipy.optimize import minimize


def plan(n, formula, lag=False):
    settings = dict(person="id", bounds={"x": 1., "t": 1., "y": 3.}, max_units=n, max_rows_per_unit=4)
    if lag:
        settings.update(time="slot", slots=4, residual_covariance="lag_one")
    return dp.LinearModel(formula, **settings).plan()


def generate(rng, n, unbalanced, crossing, slope_range, h):
    # All draws are bounded without clipping. e_t = a eta_t + b eta_{t-1}.
    a = (math.sqrt(.5 + 2*h) + math.sqrt(.5 - 2*h))/2
    b = h/a
    sites = .3 * rng.choice([-1,1],size=7)
    data = []
    for p in range(n):
        up, uz = rng.choice([-1,1],size=2)
        slope = .16*up + math.sqrt(.16-.16**2)*uz
        e = rng.choice([-1,1],size=5)
        count = rng.choice([1,2,4],p=[.5,.25,.25]) if unbalanced else 4
        slots = sorted(rng.choice(4, size=count, replace=False))
        unit = []
        for slot in slots:
            site = (p+slot) % 7 if crossing else p % 7
            x, t = rng.uniform(-1,1), rng.uniform(-slope_range,slope_range)
            y = .2 + .4*x - .3*t + .5*up + slope*t + sites[site] + a*e[slot+1] + b*e[slot]
            assert abs(y) <= 3
            unit.append((int(slot), int(site), [[x],[t],[y]]))
        data.append(unit)
    return data


def fit(plan, raw, scale, rng):
    noisy = np.array(raw) + (rng.normal(0,scale,len(raw)) if scale else 0.)
    try:
        moments = plan.moments_from_release(noisy,scale=scale)
        return plan.fit_from_moments(moments)[0]
    except dp.OpenDPException:
        return None


def scale(plan, rho):
    def candidate(sigma):
        measurement = plan.make_measurement(scale=sigma,retain_moments=True)
        return SimpleNamespace(check=measurement.check, scale=sigma)

    return calibrate(candidate,1,dp.PrivacyBudget(zCDP=(rho,0.))).scale


def component_system(plan, physical):
    logical = np.array(plan.moments_from_release(physical).noise.view(physical))
    q = 6 if plan._lag else 5
    return logical[:16*q].reshape(q,4,4), logical[16*q:].reshape(q,q)


def constrained_reference(d, r):
    """Independent SLSQP in actual covariance coordinates, not a cone projection."""
    q = len(r)
    scale = np.linalg.norm(d)
    d, r = d/scale, r/scale
    column = np.linalg.norm(d,axis=0)
    if np.any(column == 0):
        return None
    d = d / column

    def objective(theta):
        residual = d@theta-r
        return (residual@residual)/2, d.T@residual

    def constraints(x):
        theta = x/column
        random_psd = theta[0]+theta[2] - math.hypot(theta[0]-theta[2],2*theta[1])
        return [random_psd,theta[4]-2*theta[5],theta[4]+2*theta[5]] if q == 6 else [random_psd]

    def jacobian(x):
        a,c,b,*_ = x/column
        norm = math.hypot(a-b,2*c)
        u,w = ((a-b)/norm,4*c/norm) if norm else (0.,0.)
        jac = [[1-u,-w,1+u,0,0,0][:q]]
        if q == 6:
            jac.extend([[0,0,0,0,1,-2],[0,0,0,0,1,2]])
        return np.array(jac)/column

    initial = np.array([.25,0.,.16,.09,.5,0.][:q])*column
    solved = minimize(objective,initial,method="SLSQP",jac=True,bounds=[
        (None,None) if j in (1,5) else (0,None) for j in range(q)],
        constraints=[dict(type="ineq",fun=constraints,jac=jacobian)], options=dict(ftol=1e-14,maxiter=1000))
    if solved.success and min(constraints(solved.x)) >= -1e-8:
        return solved.x/column
    return None


def mixed_components(v):
    person = v.blocks["id"]
    out = dict(person=person["(Intercept)","(Intercept)"],cross=person["(Intercept)","t"],
               slope=person["t","t"],site=v.blocks["site"]["(Intercept)","(Intercept)"],residual=v.residual)
    return out if v.lag_one is None else dict(out,lag=v.lag_one)


def run(n, imbalance, crossing, slope_range, h, rho, trials, seed):
    rng = np.random.default_rng(seed)
    lag = h != 0
    mixed = plan(n,"y ~ x+t+(1+t | id)+(1 | site)",lag)
    intercept = plan(n,"y ~ x+t+(1 | id)")
    pooled = plan(n,"y ~ x+t")
    scale_m, scale_l, split_m, split_p = (scale(p,r) for p,r in
                                        [(mixed,rho),(intercept,rho),(mixed,rho/2),(pooled,rho/2)])
    records = defaultdict(list)
    flags = defaultdict(Counter)
    truth = {"person":.25, "cross":.08, "slope":.16, "site":.09, "residual":.5, "lag":h}
    for _ in range(trials):
        people = generate(rng,n,imbalance,crossing,slope_range,h)
        mixed_raw = mixed.transformation([[([slot,key] if lag else [key],row) for slot,key,row in u] for u in people])
        base = [[([],row) for _,_,row in u] for u in people]
        intercept_raw, pooled_raw = intercept.transformation(base), pooled.transformation(base)
        independent = fit(pooled,pooled_raw,split_p,rng)
        no_noise = fit(mixed,mixed_raw,0,rng)
        t, d = component_system(mixed,mixed_raw)
        oracle_c = np.array([-.2,-.4,.3,1])
        oracle = constrained_reference(d,oracle_c@t@oracle_c)
        if oracle is not None:
            for name,val in zip(truth,oracle):
                records["oracle",name].append(val-truth[name])
        v0 = None if no_noise is None else no_noise.variance_components
        if v0 is not None and v0.blocks is not None:
            fitted_c = np.array([-no_noise.intercept_[0], *(-np.array(no_noise.coef_[0])),1])
            r = fitted_c@t@fitted_c
            reference = constrained_reference(d,r)
            theta = np.array(list(mixed_components(v0).values()))
            if reference is not None:
                loss = lambda estimate: np.linalg.norm(d@estimate-r)**2
                assert abs(loss(theta)-loss(reference)) <= 1e-6*(1+loss(reference)), (loss(theta),loss(reference),theta,reference)
                flags["no_noise"]["matched_reference"] += 1
            if oracle is not None:
                for k,val,expected in zip(truth,theta,oracle):
                    records["plugin_delta",k].append(val-expected)
        outputs = [("no_noise",no_noise,None),
                   ("mixed",fit(mixed,mixed_raw,scale_m,rng),None),
                   ("intercept",fit(intercept,intercept_raw,scale_l,rng),None),
                   ("split",fit(mixed,mixed_raw,split_m,rng),independent)]
        for name, state, prediction_state in outputs:
            if state is None:
                flags[name]["fixed_unavailable"] += 1
            v = None if state is None else state.variance_components
            if v is not None:
                flags[name][v.status] += 1
                if name == "intercept" and v.blocks is not None:
                    person = v.blocks["id"]["(Intercept)","(Intercept)"]
                    records[name,"person"].append(person-truth["person"])
                    records[name,"residual"].append(v.residual-truth["residual"])
                if name != "intercept" and v.condition is not None:
                    records[name,"condition"].append(v.condition)
                if name != "intercept" and v.blocks is not None:
                    for k,val in mixed_components(v).items():
                        records[name,k].append(val-truth[k])
            fixed = prediction_state if name == "split" else state
            if fixed is not None and name != "no_noise":
                records[name,"prediction"].append(fixed.predict([{"x":.5,"t":-.5}])[0]-.55)
    print(f"n={n} imbalance={imbalance} crossing={crossing} t_range={slope_range} h={h} rho={rho:g} trials={trials}")
    print("widths", *(p.transformation.output_domain.size for p in (mixed,intercept,pooled)),
          "scales", *(f"{s:.5g}" for s in (scale_m,scale_l,split_m,split_p)))
    for name in ("oracle","plugin_delta","no_noise","mixed","intercept","split"):
        print(name, dict(flags[name]), " ".join(
            f"{k}={np.mean(v):.4g}/{np.sqrt(np.mean(np.square(v))):.4g}[{len(v)}]" for (m,k),v in records.items() if m == name))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=12)
    args = parser.parse_args()
    for n, imbalance, crossing, varied, h in ((24,False,False,1.,0.),(96,True,True,.3,.1)):
        for rho in (1.,1e8):
            run(n,imbalance,crossing,varied,h,rho,args.trials,321+int(rho))
