"""Conditional temporal fits against exact and independently aligned references."""
import math
from fractions import Fraction
from itertools import accumulate, combinations_with_replacement
import struct
from unittest.mock import patch

import numpy as np
import opendp.prelude as dp


def check_temporal_regression():
    def rejects(f):
        try:
            f()
        except (ValueError, TypeError, dp.OpenDPException):
            return
        raise AssertionError('expected a rejected temporal request')

    groups = [[(0,1),(1,2),(2,4),(4,8)], [(0,3),(2,5),(3,6),(3,9),(4,7),(5,0)],
              [(0,-1),(1,0),(2,3),(3,2)]]
    rows = [[([t],[[y]]) for t,y in group] for group in groups]
    options = dict(person='id',time='slot',slots=6,max_units=4,max_rows_per_unit=6,bounds={'y':9},response_gram=True)
    formulas = {'ar1':'y ~ lag(y,1)', 'gap':'y ~ lag(y,2)', 'ar2':'y ~ lag(y,1) + lag(y,2)'}
    ar1, gap, ar2 = formulas.values()
    model = dp.LinearModel(formulas, retain_moments=True, **options)
    plan = model.plan()
    tx = plan.transformation
    raw = tx(rows)
    moments = plan.moments_from_release(raw, scale=0.)
    assert raw == [6,11,33,16,12,64,3,9,29,14,1,5,13,2,0,2,6,29,167,83,12,52]
    assert tx([*map(lambda u: u[::-1],rows[::-1]),[]]) == raw
    sparse = dp.LinearModel(formulas, **{**options,'slots':10**7}).plan()
    assert sparse.transformation(rows) == raw
    assert tx(rows[1:])[0] == 4
    assert tx([]) == [0.]*len(raw)
    states = plan.fit_from_moments(moments)
    assert plan.make_measurement(scale=0)(rows) == states
    # Fresh fitting binds and solves natively, without invoking the host refit
    # or the moment-only measurement. A refit then reads that exact noisy draw.
    scale = .25
    noisy = plan.make_measurement(scale=scale, retain_moments=True)
    with patch.object(type(plan), 'fit_from_moments', side_effect=AssertionError('host refit on fresh draw')), \
         patch.object(type(plan), 'make_moment_measurement', side_effect=AssertionError('host moment measurement')):
        direct, retained_draw = noisy(rows)
    assert direct == plan.fit_from_moments(retained_draw)
    assert not plan._fit_handle('mixed', scale, True)
    assert not plan._fit_handle('linear', scale, True)
    assert retained_draw.noise.scale == scale and retained_draw._draw != tuple(raw)
    moment_only = plan.make_moment_measurement(scale=scale)
    for d in range(3):
        assert noisy.map(d).delta([0., 1.]) == moment_only.map(d).delta([0., 1.])
    for state, expected, hs in zip(states, [(32/15,-3/20),(64/21,25/28),(17/4,-3/4,5/4)],
                                    [(0,1),(0,2),(0,1,2)],strict=True):
        np.testing.assert_allclose((*state.intercept_, *state.coef_[0]),expected,atol=1e-14)
        assert state.temporal_offsets == hs
    assert 'invalid_mass' in plan.fit_from_moments(plan.moments_from_release(tx([])))[0].fixed_status

    grams = [[[6,12,11],[12,64,16],[11,16,33]], [[6,12,29],[12,52,83],[29,83,167]],
             [[3,5,0,9],[5,13,2,14],[0,2,2,1],[9,14,1,29]]]
    def complete(lags):
        columns = [(), *((0,0,h) for h in lags), (0,0,0)]
        terms = [tuple(columns[k] for k in (i,j) if columns[k])
                 for i,j in combinations_with_replacement(range(len(columns)),2)]
        return [{'window':(lags,term)} for term in terms]
    low, views = dp.t.compile_moment_views(tx.input_domain,tx.input_metric,consumers={
        name: complete(lags) for name,lags in zip(formulas,[(1,),(2,),(1,2)],strict=True)})
    assert low(rows) == raw and all(low.map(d) == tx.map(d) for d in (0,1,2))

    # Check the same partitions with an additional, unused discrete lane.
    import opendp._backend as backend
    import opendp.fitting as fitting

    def packed_space_for(transform):
        metric = transform.input_metric
        space = backend._space(transform.input_domain, metric)
        roles = backend._encode(backend._Code.NAT_LIST, (1,0))
        domain_handle = backend._call('space_domain', space._h)
        batch_domain = backend._call('domain_moment_batch', domain_handle, roles._h)
        return backend.Space(backend._call('space_new', batch_domain, metric))

    def redirect(module, constructor, batch_space):
        call = module._call
        return patch.object(module, '_call', lambda name, *args:
            call(name, batch_space._h, *args[1:]) if name == constructor else call(name, *args))

    batch_space = packed_space_for(tx)
    with redirect(fitting, 'make_temporal_fit_layout', batch_space):
        packed_plan = model.plan()
    with redirect(backend, 'make_temporal_moment_views', batch_space):
        packed_low, packed_views = dp.t.compile_moment_views(tx.input_domain, tx.input_metric, consumers={
            name: complete(lags) for name,lags in zip(formulas,[(1,),(2,),(1,2)],strict=True)})

    def packed_value(units, widths=(1,)):
        flat = [r for unit in units for r in unit]
        keys = backend._pack_moment_words(k[0] for k,_ in flat)
        keys += backend._pack_moment_words(2**53+i for i in range(len(flat)))
        offsets = backend._pack_moment_words(accumulate(map(len,units),initial=0))
        numbers = [v for _,fields in flat for lane in fields for v in lane]
        return backend._moment_batch_value(len(flat),widths,(1,0),numbers,keys,offsets)

    def packed_invoke(transform, batch):
        return backend._decode(backend._Value(backend._result('dyn_invoke', transform._h, batch._h)))

    def bits(draw):
        return struct.pack(f'>{len(draw)}d', *draw)

    legacy = model._fit_plan(tx.input_domain, tx.input_metric, packed=False)
    assert tx._input_space._carrier == backend._Code.MOMENT_BATCH
    for old,new in ((legacy.transformation,packed_plan.transformation),(low,packed_low)):
        assert [new.map(d) for d in (0,1,2)] == [old.map(d) for d in (0,1,2)]
        for units in (rows,[*map(lambda u: u[::-1],rows[::-1]),[]],rows[1:],[]):
            assert bits(packed_invoke(new,packed_value(units))) == bits(old(units))
        rejects(lambda: packed_invoke(new,packed_value([[([6],[[1.]])]])))
    # Exercise component addressing across a zero-width field. Unselected
    # components must not be mistaken for lagged operands.
    vector_domain = dp.grouped_moments_domain([(2, 13.), (0, 0.), (1, 2.)], max_units=4,
        max_rows_per_unit=6, shared_inner=True, time_key=0, slots=6)
    consumers = {'window': [{'window': ((1,), ())}, {'window': ((1,), ((0, 1, 1), (2, 0, 0)))}]}
    vector_legacy, vlogical = dp.t.compile_moment_views(vector_domain, tx.input_metric, consumers=consumers)
    with redirect(backend, 'make_temporal_moment_views', packed_space_for(vector_legacy)):
        vector_packed, vpacked = dp.t.compile_moment_views(vector_domain, tx.input_metric, consumers=consumers)
    vector_rows = [[(keys, [[-y, y], [], [2.]]) for keys, ((y,),) in unit] for unit in rows]
    for units in (vector_rows, [*map(lambda u: u[::-1], vector_rows[::-1]), []]):
        logical = vector_legacy(units)
        indexed = packed_invoke(vector_packed, packed_value(units, (2,0,1)))
        assert bits(indexed) == bits(logical)
        assert vpacked['window'](indexed) == vlogical['window'](logical) == [6., 24.]
    assert [vector_packed.map(i) for i in range(3)] == [vector_legacy.map(i) for i in range(3)]

    assert packed_plan.fit_from_moments(packed_plan.moments_from_release(raw,scale=0.)) == states
    rejects(lambda: packed_plan.fit_from_moments(sparse.moments_from_release(raw)))
    for name in views:
        assert packed_views[name].exact(raw) == views[name].exact(raw)
    for g,v in zip(grams,views.values(),strict=True):
        assert v(raw) == [g[i][j] for i,j in combinations_with_replacement(range(len(g)),2)]
        weights = [(-1)**i for i in range(len(v))]
        assert sum(q*a for q,a in zip(v.exact(raw),weights,strict=True)) == sum(
            Fraction(z)*q for z,q in zip(raw,v.adjoint(weights),strict=True))
    same, v = dp.t.compile_moment_views(tx.input_domain,tx.input_metric,consumers={'ar1_on_ar2':[
        {'window':((1,2),term)} for term in [(),((0,0,1),),((0,0,0),),((0,0,1),(0,0,1)),((0,0,1),(0,0,0))]]})
    n,sx,sy,sxx,sxy = v['ar1_on_ar2'](same(rows))
    assert (n*sxy-sx*sy)/(n*sxx-sx*sx) == -3/14

    reversed_plan = dp.LinearModel({'dup':ar1, 'rev':'y ~ lag(y,2) + lag(y,1)', 'gap':gap,
                                    'ar1':ar1}, **options).plan()
    assert reversed_plan.transformation(rows) == raw
    assert [reversed_plan.transformation.map(d) for d in (0,1,2)] == [tx.map(d) for d in (0,1,2)]
    perturbed = [v+(j+1)/1000 for j,v in enumerate(raw)]
    noisy = plan.moments_from_release(perturbed, scale=1.)
    packed_noisy = packed_plan.moments_from_release(perturbed, scale=1.)
    assert (packed_plan.fit_from_moments(packed_noisy) == packed_plan.fit_from_moments(noisy)
            == plan.fit_from_moments(packed_noisy) == plan.fit_from_moments(noisy))
    reversed_states = reversed_plan.fit_from_moments(noisy)
    assert reversed_states[0] == reversed_states[3]
    q = dp.LinearModel(ar1,**options).plan()
    projected = q.project_moments(noisy)
    assert projected.statistics == tuple(perturbed[:6])
    assert (projected.noise.view.size,projected.noise.scale) == (len(raw),1.)
    n,sy,_,sxy,sx,sxx = perturbed[:6]
    slope = (n*sxy-sx*sy)/(n*sxx-sx*sx)
    with patch.object(type(q), '_selection', side_effect=AssertionError('host projection during refit')):
        refit = q.fit_from_moments(projected)
        assert refit == q.fit_from_moments(noisy)
        assert abs(refit[0].coef_[0][0]-slope) < 1e-14
        rejects(lambda: dp.LinearModel(ar2,**options).plan().fit_from_moments(projected))
    only_ar2 = dp.LinearModel(ar2,**options).plan()
    # The final root partition is also non-leading in this restricted view,
    # but its offset changes when the first root partition is dropped.
    tail_plan = dp.LinearModel({'gap': gap, 'ar2': ar2}, **options).plan()
    tail = tail_plan.project_moments(packed_noisy)
    assert tail.statistics == tuple(perturbed[6:])
    last = dp.LinearModel(gap, **options).plan()
    direct_last = last.project_moments(noisy)
    nested_last = last.project_moments(tail)
    assert nested_last.statistics == direct_last.statistics == tuple(perturbed[16:])
    assert nested_last.noise.view.rows == direct_last.noise.view.rows
    assert last.fit_from_moments(tail) == last.fit_from_moments(noisy)
    rejects(lambda: q.fit_from_moments(tail))
    rejects(lambda: q.fit_from_moments(only_ar2.moments_from_release(only_ar2.transformation(rows))))
    rejects(lambda: dp.LinearModel(ar1,**{**options,'max_rows_per_unit':1}).plan())
    rejects(lambda: dp.LinearModel('y ~ lag(y, 6)',**options).plan())
    rejects(lambda: dp.LinearModel('y ~ lag(y, 1.0)',**options).plan())
    rejects(lambda: dp.LinearModel('y ~ y + lag(y, 1)',**options).plan())
    for formula in (ar1, formulas):
        for explicit in (dict(intercept=False), dict(responses=['y']), dict(terms=[])):
            rejects(lambda: dp.LinearModel(formula, **options, **explicit).plan())
    no_intercept = dp.LinearModel(ar1 + ' - 1', **options).plan()
    assert no_intercept.make_measurement(scale=0)(rows)[0].intercept_ == (0.,)

    history = [(0,{'y':1}),(3,{'y':6}),(3,{'y':9})]
    preds = states[0].predict_temporal([(2,{}),(1,{}),(4,{})],history)
    assert [x['reason'] for x in preds] == ['missing y at slot 1',None,'ambiguous history at slot 3']
    predict = states[0].predict_temporal
    assert predict([(1,{'id':'a'})],[(0,{'id':'a','y':1})]) == [preds[1]]
    rejects(lambda: predict([(1,{'id':'a'})],[(0,{'id':'b','y':1})]))
    rejects(lambda: predict([(2,{})],[(0,{'id':'a','y':1}),(1,{'id':'b','y':2})],recursive=True))
    rejects(lambda: predict([(1,{'id':None})],[(0,{'y':1})]))
    recursive = states[0].predict_temporal([(2,{'y':99}),(1,{'y':-99})],history+[(1,{'y':100})],recursive=True)
    np.testing.assert_allclose([x['value'] for x in recursive], [32/15-.15*(32/15-.15),32/15-.15])
    assert states[0].predict_temporal([(1,{}),(3,{})],[(0,{'y':1}),(2,{'y':99})],
                                      recursive=True)[1]['reason'] == 'missing y at slot 2'
    rejects(lambda: states[0].predict([{'y':1}]))
    rejects(lambda: states[0]._inference_args('predict',tx.input_domain.row_domain))

    budget = dp.PrivacyBudget(zCDP=(.5,0.))
    scale = float(tx.map(1))
    if Fraction(scale) < tx.map(1):
        scale = math.nextafter(scale,math.inf)
    for checked in (plan, packed_plan):
        assert checked.make_measurement(scale=scale).check(1,budget)
        assert not checked.make_measurement(scale=math.nextafter(scale,0.)).check(1,budget)
    context = dp.Context.compositor(rows,dp.unit_of(contributions=1),dp.loss_of(rho=1.),
                                    domain=tx.input_domain,split_evenly_over=1)
    fitted = context.query().sklearn(model).release()
    with patch.object(type(fitted), 'plan', side_effect=AssertionError('replanning unchanged fit')):
        assert fitted.refit() == fitted.state_
    from opendp import fitting
    call = fitting._call

    def logical_only(name, *args):
        assert name not in ('make_temporal_fit_layout', 'fit_plan_info')
        return call(name, *args)

    with patch.object(fitting, '_call', side_effect=logical_only):
        visible = fitted.project(ar1)
        refitted = fitted.refit(ar1)
        assert visible.noise.shares_draw(fitted.moments_.noise)
        assert visible._plan.fit_from_moments(visible) == (refitted,)
        rejects(lambda: fitted.refit('y ~ lag(y,3)'))
    rejects(lambda: fitted.predict_temporal([(1,{'id':'a'})],[(0,{'id':'b','y':1})],equation='ar1'))
    rejects(lambda: refitted.predict_temporal([(1,{'id':'a'})],[(0,{'id':'b','y':1})]))
    assert len(context.current_privacy_loss()) == 1 and not context.remaining_privacy_loss()

    # An independently constructed common-window design, including lagged
    # endogenous variables and an overidentified first stage with controls.
    rng = np.random.default_rng(23)
    raw_rows, windows = [], []
    for person in range(20):
        x,u,z = rng.uniform(-1,1,(3,8))
        d = 2*z + rng.uniform(-.3,.3,8)
        y = .7*x + 1.5*np.r_[0,d[:-1]] + rng.uniform(-.2,.2,8)
        w = 1+x/2
        excluded = person%8
        occupied = set(range(8))-{excluded, (excluded+4)%8}
        data = np.array([x,u,z,d,y,w]).T
        unit = [(t, data[t]) for t in range(8) if t != excluded]
        unit.append(((excluded+4)%8,data[(excluded+4)%8]))
        raw_rows.append([([t],[[j] for j in values]) for t,values in reversed(unit)])
        windows.extend((data[t],data[t-1],data[t-2]) for t in sorted(occupied)
                       if t-1 in occupied and t-2 in occupied)
    now, lag1, lag2 = np.array(windows).transpose(1,0,2)
    shared = dict(person='id',time='slot',slots=8,max_units=20,max_rows_per_unit=8,
                  bounds=dict(x=1,u=1,z=1,d=3,y=5,w=2), response_gram=True)
    iv = dp.LinearModel('y ~ x + iv(lag(d,1), lag(z,1) + lag(z,2))',**shared).plan()
    release = iv.moments_from_release(iv.transformation(raw_rows))
    state, = iv.fit_from_moments(release)
    assert iv.make_measurement(scale=0.)(raw_rows) == (state,)
    first, = iv.fit_from_moments(release,first_stage=True)
    Z = np.c_[np.ones(len(now)),now[:,0],lag1[:,2],lag2[:,2]]
    X = np.c_[Z[:,:2],lag1[:,3]]
    Q = np.linalg.qr(Z,mode='reduced')[0]
    expected = np.linalg.lstsq(Q.T @ X,Q.T @ now[:,4],rcond=None)[0]
    np.testing.assert_allclose((*state.intercept_,*state.coef_[0]), expected, atol=1e-12)
    np.testing.assert_allclose((*first.intercept_,*first.coef_[0]),
                               np.linalg.lstsq(Z,lag1[:,3],rcond=None)[0], atol=1e-12)
    assert first.response_names_ == ('lag(d, 1)',)
    assert state.feature_names_ == ('x','lag(d, 1)')

    penalty = np.diag([.2,.3,.4]); penalty[0,1] = penalty[1,0] = .05
    var_model = dp.LinearModel('y + u ~ x:lag(y,1) + lag(u,2) + x',weight='w',penalty_matrix=penalty,**shared)
    var = var_model.plan()
    var_draw = var.transformation(raw_rows)
    state, = var.fit_from_moments(var.moments_from_release(var_draw))
    with redirect(fitting, 'make_temporal_fit_layout', packed_space_for(var.transformation)):
        packed_var = var_model.plan()
    packed_draw = packed_invoke(packed_var.transformation,packed_value(raw_rows,(1,)*6))
    assert bits(packed_draw) == bits(var_draw)
    assert packed_var.fit_from_moments(packed_var.moments_from_release(packed_draw)) == (state,)
    smaller = dp.LinearModel('y ~ x:lag(y,1) + lag(u,2)', weight='w', **shared).plan()
    full = var.moments_from_release(var_draw)
    visible = smaller.project_moments(full)
    assert smaller.fit_from_moments(visible) == smaller.fit_from_moments(full)
    # Compose two restrictions in the same window. Dropping the intercept
    # removes coordinates, and reversing the predictors changes output order.
    restricted = dp.LinearModel('y ~ lag(u,2) + x:lag(y,1) - 1', weight='w', **shared).plan()
    nested = restricted.project_moments(visible)
    assert len(nested.statistics) < len(visible.statistics) < len(full.statistics)
    assert nested.noise.shares_draw(full.noise)
    restricted_state, = restricted.fit_from_moments(visible)
    assert (restricted.fit_from_moments(nested) == restricted.fit_from_moments(full)
            == (restricted_state,))
    Xi = np.c_[lag2[:,1],now[:,0]*lag1[:,4]]
    sqrt_w = np.sqrt(now[:,5])
    np.testing.assert_allclose(restricted_state.coef_[0],
        np.linalg.lstsq(Xi*sqrt_w[:,None],now[:,4]*sqrt_w,rcond=None)[0], atol=1e-12)
    assert restricted_state.intercept_ == (0.,)
    assert restricted_state.feature_names_ == ('lag(u, 2)', 'x:lag(y, 1)')
    # The offsets still match, but the hidden current-slot x and response u
    # are no longer available through the visible weighted design.
    rejects(lambda: var.fit_from_moments(visible))
    X = np.c_[np.ones(len(now)),now[:,0]*lag1[:,4],lag2[:,1],now[:,0]]
    Y = now[:,[4,1]]
    W = now[:,5,None]
    ridge = np.pad(penalty,((1,0),(1,0)))
    expected = np.linalg.solve(X.T @ (X*W)+ridge, X.T @ (Y*W))
    np.testing.assert_allclose(np.c_[state.intercept_,state.coef_].T,expected,atol=1e-12)
    residual = Y-X@expected
    np.testing.assert_allclose(state.temporal_diagnostics[1], residual.T @ (residual*W), atol=1e-11)
    prediction = state.predict_temporal([(2,{'x':.25})],[(0,{'u':.7}),(1,{'y':-.45})])[0]
    np.testing.assert_allclose(prediction['value'], [1,.25*(-.45),.7,.25]@expected,atol=1e-12)
