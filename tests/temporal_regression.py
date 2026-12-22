"""Conditional temporal fits against exact and independently aligned references."""
import math
from fractions import Fraction
from itertools import accumulate, combinations_with_replacement
import struct
from unittest.mock import patch

import numpy as np
import opendp.prelude as dp
from opendp.fitting import _fit_space


def check_lagged_covariance():
    import pandas as pd

    site0 = 2**54
    groups = []
    for person in range(12):
        xs = [(person*3 + t*t) % 11 - 5 for t in range(6)]
        rows = []
        for t in range(6):
            site = (person+t*(1+person%3)+t//2) % 3
            y = 1 + 2*xs[t-1] + (site-1)*6 + (person+2*t) % 5 - 2
            rows.append((t, site0+site, xs[t], y))
        groups.append(rows[::-1])
    groups[0] = [r for r in groups[0] if r[0] != 2] + [groups[0][-1]]
    groups.append([(0, site0, 0, 0), (2, site0, 5, 20)])
    rows = [[([t,s],[[x],[y]]) for t,s,x,y in group] for group in groups]
    aligned, wrong_keys = [], []
    for group in groups:
        people, lag_site = [], []
        for t, site, _, y in group:
            prior = [(s,x) for time, s, x, _ in group if time == t-1]
            if len(prior) == 1 and sum(time == t for time, *_ in group) == 1:
                s, x = prior[0]
                people.append(([site], [[x], [y]]))
                lag_site.append(([s], [[x], [y]]))
        aligned.append(people)
        wrong_keys.append(lag_site)
    common = dict(person='id', max_units=16, bounds={'x':5,'y':32})
    try:
        dp.LinearModel('y ~ lag(x,1) + (1 | site)', time='slot', slots=6, max_rows_per_unit=6,
                       residual_covariance='lag_one', **common).plan()
    except ValueError as err:
        assert 'not both' in str(err)
    else:
        raise AssertionError('accepted raw residual lag-one on a complete-window fit')
    model = dp.LinearModel('y ~ lag(x,1) + (1 | site)', time='slot', slots=6, max_rows_per_unit=6,
                           retain_moments=True, **common)
    plan = model.plan()
    reference = dp.LinearModel('y ~ x + (1 | site)', max_rows_per_unit=5, **common).plan()
    raw = plan.transformation(rows)
    assert raw == reference.transformation(aligned) != reference.transformation(wrong_keys)
    gaussian = plan.transformation >> dp.m.then_gaussian(scale=.01)
    measuring = plan.make_measurement(scale=.01, retain_moments=True)
    for d in (0,1,2):
        assert measuring.map(d).delta([0.,1.]) == gaussian.map(d).delta([0.,1.])
    reference_state, = reference.fit_from_moments(reference.moments_from_release(raw, scale=0.))
    fresh, retained = plan.make_measurement(scale=0., retain_moments=True)(rows)
    state, = fresh
    assert fresh == plan.fit_from_moments(retained)
    with patch('opendp.measurements.then_gaussian', side_effect=AssertionError('host Gaussian composition')):
        moments_only = plan.make_moment_measurement(scale=0.)(rows)
    assert moments_only.statistics == retained.statistics == tuple(raw)
    assert moments_only.noise == retained.noise and moments_only.noise.scale_source == 'measurement'
    assert not moments_only.noise.shares_draw(retained.noise)
    assert state.coef_ == reference_state.coef_ and state.intercept_ == reference_state.intercept_
    assert state.variance_components == reference_state.variance_components
    assert state.variance_components.blocks['site']['(Intercept)', '(Intercept)'] > 0
    assert state.variance_components.lag_one is None
    assert state.temporal_offsets == (0,1) and state.feature_names_ == ('lag(x, 1)',)
    assert state.predict_temporal([(2,{})], [(1,{'x':3})])[0]['value'] == state.intercept_[0] + 3*state.coef_[0][0]
    samples = [(p,t,s,x,y) for p, group in enumerate(groups) for t,s,x,y in group]
    frame = pd.DataFrame(samples, columns=['id','slot','site','x','y'])
    model.fit(frame, privacy_unit=dp.unit_of(contributions=1), privacy_loss=dp.loss_of(rho=1e20))
    assert model.state_ is not None and model.refit() == model.state_
    unit, loss = dp.unit_of(contributions=1), dp.loss_of(rho=1e20)
    domain = plan.transformation.input_domain
    context = dp.Context.compositor(rows, unit, loss, domain=domain, split_evenly_over=2)
    query = context.query().sklearn(model)
    measurement = query.resolve()
    assert not context.current_privacy_loss()
    budget = context.remaining_privacy_loss()[0]
    assert measurement.check(1,budget)
    fitted = query.release()
    assert len(context.current_privacy_loss()) == 1
    selected = fitted.project('y ~ lag(x, 1)')
    assert selected.noise.shares_draw(fitted.moments_.noise)
    assert fitted.refit('y ~ lag(x, 1)') == selected._plan.fit_from_moments(selected)[0]
    assert fitted.refit('y ~ lag(x, 1) + (1 | site)') == fitted.state_
    for attempt in (lambda: fitted.refit('y ~ lag(x, 2) + (1 | site)'),
                    lambda: fitted.moments_._plan.fit_from_moments(selected)):
        try:
            attempt()
        except (ValueError, dp.OpenDPException):
            pass
        else:
            raise AssertionError('reopened hidden covariance or changed the window support')
    assert len(context.current_privacy_loss()) == 1

    # Use the same complete windows for the covariance fit and all panel
    # estimands. Validate centering and size weighting independently.
    effects = ('pooled', 'within', 'between')
    panel_model = model.__sklearn_clone__()
    panel_model.panel = effects
    panels = panel_model.plan()
    panel_reference = dp.LinearModel('y ~ x + (1 | site)', max_rows_per_unit=5, panel=effects, **common).plan()
    panel_raw = panels.transformation(rows)
    assert panel_raw == panel_reference.transformation(aligned)
    assert all(panels.transformation.map(d) == panel_reference.transformation.map(d) for d in (0,1,2))
    states, panel_draw = panels.make_measurement(scale=0., retain_moments=True)(rows)
    assert states == panels.fit_from_moments(panel_draw)
    assert states[0].variance_components == reference_state.variance_components
    assert states[1].coef_ == state.coef_
    xy = [np.asarray([r[1] for r in person]).reshape(-1,2) for person in aligned if person]
    centered = np.concatenate([person-person.mean(axis=0) for person in xy])
    means = np.concatenate([np.tile(person.mean(axis=0), (len(person),1)) for person in xy])
    within = np.linalg.lstsq(centered[:,:1], centered[:,1], rcond=None)[0][0]
    between_intercept, between = np.linalg.lstsq(np.column_stack((np.ones(len(means)),means[:,0])),
                                                means[:,1], rcond=None)[0]
    np.testing.assert_allclose(states[2].coef_[0], [within], atol=1e-13)
    np.testing.assert_allclose([states[3].intercept_[0], states[3].coef_[0][0]], [between_intercept,between], atol=1e-13)
    np.testing.assert_allclose(states[2].predict_change([{'lag(x, 1)':3}], [{'lag(x, 1)':1}]),
                               [2*states[2].coef_[0][0]], atol=1e-13)
    assert panel_draw.panel_moments('within')[1].shares_draw(panel_draw.noise)
    panel_context = dp.Context.compositor(rows, unit, loss, domain=domain, split_evenly_over=2)
    fitted_panel = panel_context.query().sklearn(panel_model).release()
    assert fitted_panel.refit(panel=effects)['within'] == fitted_panel.refit()['within']
    narrow = fitted_panel.project('y ~ lag(x,1)')
    assert narrow.noise.shares_draw(fitted_panel.moments_.noise)
    try:
        narrow.panel_moments('within')
    except ValueError:
        pass
    else:
        raise AssertionError('covariance projection reopened panel statistics')
    assert len(panel_context.current_privacy_loss()) == 1

    independent = panel_model.__sklearn_clone__()
    independent.panel_formula = 'y ~ x'
    import opendp.fitting as fitting
    native = fitting._call

    def no_schema_lookup(name, *args):
        assert name != 'moment_views'
        return native(name, *args)

    with patch.object(fitting, '_call', side_effect=no_schema_lookup):
        combo = independent.plan()
        raw_panel = dp.LinearModel('y ~ x', max_rows_per_unit=6, panel=effects, **common).plan()
    raw_people = [[([], numeric) for _,numeric in person] for person in rows]
    panel_result, panel_release = raw_panel.make_measurement(scale=0., retain_moments=True)(raw_people)
    for penalties in ((1.,), (0., 0.)):
        try:
            panel_release.fit(*penalties)
        except dp.OpenDPException:
            pass
        else:
            raise AssertionError('native panel refit must accept exactly one zero penalty')
    combo_result, combo_release = combo.make_measurement(scale=0., retain_moments=True)(rows)
    assert combo_result == (state, *panel_result) == combo.fit_from_moments(combo_release)
    draw = combo.transformation(rows)
    assert draw == raw + raw_panel.transformation(raw_people)
    assert draw == independent._fit_plan(_fit_space(domain, combo.transformation.input_metric)).transformation(rows)
    for d in (0,1,2):
        # Check the public direct-sum map against the independently planned
        # blocks, including their numerical allowances, in exact arithmetic.
        q = Fraction(plan.transformation.map(d)) ** 2 + Fraction(raw_panel.transformation.map(d)) ** 2
        radius = Fraction(combo.transformation.map(d))
        assert radius >= 0 and radius ** 2 >= q
        if radius:
            assert max(0, radius - Fraction(1, q.denominator * 2**53)) ** 2 <= q
        gaussian = combo.transformation >> dp.m.then_gaussian(scale=.01)
        assert combo.make_measurement(scale=.01).map(d).delta([0.,1.]) == gaussian.map(d).delta([0.,1.])
    for e in effects:
        stats, noise = combo_release.panel_moments(e)
        assert stats == panel_release.panel_moments(e)[0]
        assert noise.shares_draw(combo_release.noise)
    failed = combo.fit_from_moments(combo.moments_from_release([0.]*len(raw) + draw[len(raw):], scale=0.))
    assert 'invalid_mass' in failed[0].fixed_status and failed[1:] == panel_result
    # Perturb the raw panel block in the other direction without changing
    # the complete-window covariance fit. Compare against an independent
    # raw-panel reconstruction, including its zero-mass policy.
    zero_panel = [0.] * (len(draw) - len(raw))
    no_panel = combo.moments_from_release(raw + zero_panel, scale=0.)
    zero_fits = raw_panel.fit_from_moments(raw_panel.moments_from_release(zero_panel, scale=0.))
    assert zero_fits != panel_result
    assert combo.fit_from_moments(no_panel) == (state, *zero_fits)
    assert combo.fit_from_moments(combo_release) == combo_result
    combo_context = dp.Context.compositor(rows, unit, loss, domain=domain, split_evenly_over=1)
    combined = combo_context.query().sklearn(independent).release()
    assert combined.refit(panel=['within'])['within'] == combined.refit()['within']
    visible = combined.project('y ~ lag(x,1)')
    assert visible.noise.shares_draw(combined.moments_.noise)
    try:
        visible.panel_moments('within')
    except ValueError:
        pass
    else:
        raise AssertionError('covariance projection reopened independent panels')
    assert len(combo_context.current_privacy_loss()) == 1 and not combo_context.remaining_privacy_loss()

    # The same source vocabulary is expanded at two offsets. Check the
    # packed and logical paths against an independently aligned mixed fit.
    schema = dict(levels=['a','b','other'], reference='a', other='other')
    factor_model = dp.LinearModel('y ~ lag(x,1) * factor(lag(g,1)) + factor(g) + (1 | site)',
                                  time='slot', slots=6, max_rows_per_unit=6, person='id', max_units=16,
                                  bounds={'x':5,'y':32,'g':None}, schema={'g':schema})
    factor_plan = factor_model.plan()
    domain = factor_plan.transformation.input_domain
    logical = factor_model._fit_plan(_fit_space(domain, factor_plan.transformation.input_metric))
    ordinary = dp.LinearModel('y ~ x * factor(before) + factor(now) + (1 | site)',
                              person='id', max_units=16, max_rows_per_unit=5,
                              bounds={'x':5,'y':32,'now':None,'before':None},
                              schema={'now':schema,'before':schema}).plan()
    factored, manual = [], []
    def code(p,t):
        return (p*p+t+t//(1+p%3)) % 3
    for p, group in enumerate(groups):
        factored.append([([t,s],[[x],[y],[code(p,t)]]) for t,s,x,y in group])
        selected = []
        for t, s, _, y in group:
            prior = [x for time, _, x, _ in group if time == t-1]
            if len(prior) == 1 and sum(time == t for time, *_ in group) == 1:
                selected.append(([s], [[prior[0]],[y],[code(p,t)],[code(p,t-1)]]))
        manual.append(selected)
    raw = factor_plan.transformation(factored)
    assert raw == logical.transformation(factored) == ordinary.transformation(manual)
    for d in (0,1,2):
        assert factor_plan.transformation.map(d) == logical.transformation.map(d) == ordinary.transformation.map(d)
    release = factor_plan.moments_from_release(raw, scale=0.)
    actual, = factor_plan.fit_from_moments(release)
    expected, = ordinary.fit_from_moments(ordinary.moments_from_release(raw, scale=0.))
    assert actual.intercept_ == expected.intercept_ and actual.variance_components == expected.variance_components
    np.testing.assert_allclose(sorted(actual.coef_[0]), sorted(expected.coef_[0]), atol=1e-13)
    actual_pred = actual.predict_temporal([(2,{'g':'unseen'})], [(1,{'x':3,'g':'b'})])[0]['value']
    np.testing.assert_allclose(actual_pred, expected.predict([{'x':3,'now':'other','before':'b'}])[0], atol=1e-13)
    factor_panels = factor_model.__sklearn_clone__()
    factor_panels.panel = ('within',)
    native = factor_panels.plan()
    native_states, native_draw = native.make_measurement(scale=0., retain_moments=True)(factored)
    assert native_states[0] == actual and native_states[1] is not None
    assert native_states == native.fit_from_moments(native_draw)
    assert native_draw.panel_moments('within')[1].shares_draw(native_draw.noise)
    factor_panels.panel_formula = 'y ~ x * factor(g)'
    factored_combo = factor_panels.plan()
    raw_factored_plan = dp.LinearModel(factor_panels.panel_formula, person='id', max_units=16, max_rows_per_unit=6,
                                      bounds={'x':5,'y':32,'g':None}, schema={'g':schema}, panel=('within',)).plan()
    raw_factored_people = [[([], numeric) for _, numeric in person] for person in factored]
    expected_panel, = raw_factored_plan.make_measurement(scale=0.)(raw_factored_people)
    assert factored_combo.make_measurement(scale=0.)(factored) == (actual, expected_panel)
    assert factored_combo.transformation(factored) == factor_panels._fit_plan(
        _fit_space(domain, factored_combo.transformation.input_metric)).transformation(factored)
    frame['g'] = [('a','b','unseen')[code(p,t)] for p,t,_,_,_ in samples]
    factor_model.retain_moments = True
    factor_model.fit(frame, privacy_unit=unit, privacy_loss=loss)
    assert factor_model.refit(factor_model.formula) == factor_model.state_
    fixed_only = 'y ~ lag(x,1) * factor(lag(g,1)) + factor(g)'
    selected = factor_model.project(fixed_only)
    assert selected.noise.shares_draw(factor_model.moments_.noise)
    assert factor_model.refit(fixed_only) == selected._plan.fit_from_moments(selected)[0]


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
    for formula, overrides in [('y ~ lag(y,6)', {}), (ar1, {'max_rows_per_unit': 1})]:
        try:
            dp.LinearModel(formula, **{**options, **overrides}).plan()
        except dp.OpenDPException:
            pass  # The checked native sample binder rejects empty support.
        else:
            raise AssertionError('accepted a temporal window with no eligible support')
    model = dp.LinearModel(formulas, retain_moments=True, **options)
    plan = model.plan()
    tx = plan.transformation
    raw = tx(rows)
    moments = plan.moments_from_release(raw, scale=0.)
    rejects(lambda: plan.moments_from_release(raw[:-1]))
    rejects(lambda: plan.moments_from_release([float('inf'), *raw[1:]]))
    assert raw == [6,11,33,16,12,64,3,9,29,14,1,5,13,2,0,2,6,29,167,83,12,52]
    assert tx([*map(lambda u: u[::-1],rows[::-1]),[]]) == raw
    sparse = dp.LinearModel(formulas, **{**options,'slots':10**7}).plan()
    assert sparse.transformation(rows) == raw
    assert tx(rows[1:])[0] == 4
    assert tx([]) == [0.]*len(raw)

    # With a duplicate slot, the raw mean and zero-lag window mean have
    # identical terms but different samples. Neither can stand in for the other.
    raw_eq = dp.LinearModel('y ~ 1', sample='rows', response_gram=True)
    equations = {'window': 'y ~ 1', 'lag': ar1, 'raw': raw_eq}
    sample_model = dp.LinearModel(equations, retain_moments=True, **options)
    sample_plan = sample_model.plan()
    sample_draw = sample_plan.transformation(rows)
    assert sample_draw == sample_model._fit_plan(
        _fit_space(sample_plan.transformation.input_domain, tx.input_metric)).transformation(rows)
    reverse = dp.LinearModel(dict(reversed(tuple(equations.items()))), **options).plan()
    assert reverse.transformation(rows) == sample_draw
    fitted, release = sample_plan.make_measurement(scale=0, retain_moments=True)(rows)
    assert fitted == sample_plan.fit_from_moments(release)
    assert reverse.fit_from_moments(release) == fitted[::-1]
    np.testing.assert_allclose([s.intercept_[0] for s in fitted], [34/12, 32/15, 49/14])
    raw_plan = dp.LinearModel('y ~ 1', sample='rows', **options).plan()
    window_plan = dp.LinearModel('y ~ 1', **options).plan()
    raw_view = raw_plan.project_moments(release)
    assert raw_view.noise.shares_draw(release.noise)
    assert raw_plan.fit_from_moments(raw_view) == (fitted[2],)
    rejects(lambda: window_plan.project_moments(raw_view))
    rejects(lambda: raw_plan.project_moments(window_plan.project_moments(release)))
    rejects(lambda: dp.LinearModel(ar1, sample='rows', **options).plan())
    gaussian = sample_plan.transformation >> dp.m.then_gaussian(scale=100.)
    for d in range(3):
        expected = gaussian.map(d).delta([0., 1., 2.])
        assert sample_plan.make_measurement(scale=100.).map(d).delta([0., 1., 2.]) == expected
        assert sample_plan.make_moment_measurement(scale=100.).map(d).delta([0., 1., 2.]) == expected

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
    with patch('opendp.measurements.then_gaussian', side_effect=AssertionError('host Gaussian composition')):
        measured = plan.make_moment_measurement(scale=0.)(rows)
    assert measured.statistics == moments.statistics and measured.noise._draw == tuple(raw)
    assert measured.noise == moments.noise and measured.noise.scale_source == 'measurement'
    assert moments.noise.scale_source == 'external' and not measured.noise.shares_draw(moments.noise)
    assert plan.fit_from_moments(measured) == states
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

    legacy = model._fit_plan(_fit_space(tx.input_domain, tx.input_metric))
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
    with patch.object(type(q), 'project_moments', side_effect=AssertionError('host projection during refit')):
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
        assert name not in ('make_temporal_fit_layout', 'fit_plan_info', 'fit_consumer_tags')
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
    sample_context = dp.Context.compositor(rows,dp.unit_of(contributions=1),dp.loss_of(rho=1e12),
                                           domain=tx.input_domain,split_evenly_over=1)
    sample_fit = sample_context.query().sklearn(sample_model).release()
    assert sample_fit.refit() == sample_fit.state_
    assert raw_plan.project_moments(sample_fit.moments_).noise.shares_draw(sample_fit.moments_.noise)
    assert len(sample_context.current_privacy_loss()) == 1 and not sample_context.remaining_privacy_loss()

    # An independently constructed common-window design, including lagged
    # endogenous variables and an overidentified first stage with controls.
    rng = np.random.default_rng(23)
    raw_rows, windows, lag_two_only = [], [], []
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
        lag_two_only.extend((data[t], data[t-2]) for t in sorted(occupied) if t-2 in occupied)
    now, lag1, lag2 = np.array(windows).transpose(1,0,2)
    shared = dict(person='id',time='slot',slots=8,max_units=20,max_rows_per_unit=8,
                  bounds=dict(x=1,u=1,z=1,d=3,y=5,w=2), response_gram=True)
    iv = dp.LinearModel('y ~ x + iv(lag(d,1), lag(z,1) + lag(z,2))',**shared).plan()
    release = iv.moments_from_release(iv.transformation(raw_rows))
    state, = iv.fit_from_moments(release)
    assert iv.make_measurement(scale=0.)(raw_rows) == (state,)
    first, = iv.fit_from_moments(release,first_stage=True)
    assert iv._fit_from_path(release,(0.,0.),first_stage=True) == ((first,), (first,))
    rejects(lambda: iv._fit_from_path(release,(0.,1.),first_stage=True))
    Z = np.c_[np.ones(len(now)),now[:,0],lag1[:,2],lag2[:,2]]
    X = np.c_[Z[:,:2],lag1[:,3]]
    Q = np.linalg.qr(Z,mode='reduced')[0]
    expected = np.linalg.lstsq(Q.T @ X,Q.T @ now[:,4],rcond=None)[0]
    np.testing.assert_allclose((*state.intercept_,*state.coef_[0]), expected, atol=1e-12)
    np.testing.assert_allclose((*first.intercept_,*first.coef_[0]),
                               np.linalg.lstsq(Z,lag1[:,3],rcond=None)[0], atol=1e-12)
    assert first.response_names_ == ('lag(d, 1)',)
    assert state.feature_names_ == ('x','lag(d, 1)')

    iv_formula = 'y ~ x + iv(lag(d,1), lag(z,1) + lag(z,2))'
    weighted_formula = 'y ~ x + lag(z,2)'
    named = dp.LinearModel({'iv': dp.LinearModel(iv_formula, weight=False, response_gram=True),
                            'wls': weighted_formula}, weight='w', **shared).plan()
    states, retained = named.make_measurement(scale=0., retain_moments=True)(raw_rows)
    with patch.object(fitting, '_call', side_effect=logical_only):
        iv_fit, wls_fit = named.fit_from_moments(retained)
    assert (iv_fit, wls_fit) == states
    np.testing.assert_allclose((*iv_fit.intercept_, *iv_fit.coef_[0]), expected, atol=1e-12)
    wls_now, wls_lag = np.array(lag_two_only).transpose(1, 0, 2)
    assert len(wls_now) > len(now)  # WLS does not require the lag-one slot.
    wls_X = np.c_[np.ones(len(wls_now)), wls_now[:, 0], wls_lag[:, 2]]
    sqrt_w = np.sqrt(wls_now[:, 5])
    wls_expected = np.linalg.lstsq(wls_X * sqrt_w[:, None], wls_now[:, 4] * sqrt_w, rcond=None)[0]
    np.testing.assert_allclose((*wls_fit.intercept_, *wls_fit.coef_[0]), wls_expected, atol=1e-12)

    # The same weighted products cover a reordered design on exactly its
    # original lag-two support, including when read through a restricted view.
    reordered = dp.LinearModel('y ~ lag(z,2) + x', weight='w', **shared).plan()
    projected = reordered.project_moments(retained)
    assert projected.noise.shares_draw(retained.noise)
    reordered_fit, = reordered.fit_from_moments(projected)
    assert (reordered_fit,) == reordered.fit_from_moments(retained)
    np.testing.assert_allclose((*reordered_fit.intercept_, *reordered_fit.coef_[0]),
                               wls_expected[[0, 2, 1]], atol=1e-12)
    rejects(lambda: iv.fit_from_moments(projected))

    # Zero weights invalidate only the centered WLS fit, not its sibling or
    # the retained workload. The weight is the last field in these rows.
    zero_weights = [[(key, [*fields[:-1], [0.]]) for key, fields in unit] for unit in raw_rows]
    zero_states, zero_draw = named.make_measurement(scale=0., retain_moments=True)(zero_weights)
    assert zero_states == (iv_fit, None)
    assert named.fit_from_moments(zero_draw) == zero_states
    assert named.fit_from_moments(named.project_moments(zero_draw)) == zero_states

    path_model = dp.LinearModel(weighted_formula, weight='w', retain_moments=True, **shared)
    path_model._ingest_release((wls_fit, retained))
    with patch.object(fitting, '_call', side_effect=logical_only) as native:
        path = path_model.refit(formula=weighted_formula, penalties=(0., 1., 1.))
    assert sum(args[0] == 'refit_retained_fit' for args, _ in native.call_args_list) == 1
    assert path == (wls_fit, path_model.refit(formula=weighted_formula, alpha=1.), path[1])
    rejects(lambda: path_model.refit(formula='y ~ x + lag(z,3)', penalties=(0.,1.)))

    categorical_rows, factor_windows = [], []
    for unit in raw_rows:
        categorical_rows.append([(key, [*fields, [key[0]%2]]) for key, fields in unit])
        counts = [key[0] for key, _ in unit]
        factor_windows.extend((t-1)%2 for t in sorted(set(counts))
                              if all(counts.count(t-h) == 1 for h in (0,1,2)))
    iv_factor = 'y ~ x * factor(lag(g,1)) + iv(lag(d,1), lag(z,1) + lag(z,2))'
    options = dict(shared, bounds=dict(shared['bounds'], g=None),
                   schema={'g': dict(levels=['a','b'], other='b')})
    factor_model = dp.LinearModel({'iv': dp.LinearModel(iv_factor, weight=False), 'wls': weighted_formula},
                                  weight='w', **options)
    factor_plan = factor_model.plan()
    factor_states, factor_draw = factor_plan.make_measurement(scale=0., retain_moments=True)(categorical_rows)
    factor_iv, factor_wls = factor_states
    constant = [[(key,[*fields,[0]]) for key, fields in unit] for unit in raw_rows]
    unavailable, unchanged = factor_plan.make_measurement(scale=0.)(constant)
    assert unavailable is None and unchanged == factor_wls
    I = np.array(factor_windows)
    C = np.c_[np.ones(len(now)), now[:,0], I, now[:,0]*I]
    Zf = np.c_[C, lag1[:,2], lag2[:,2]]
    Xf = np.c_[C, lag1[:,3]]
    Qf = np.linalg.qr(Zf, mode='reduced')[0]
    expected_factor = np.linalg.lstsq(Qf.T @ Xf, Qf.T @ now[:,4], rcond=None)[0]
    assert factor_iv.feature_names_ == ('x','factor(lag(g, 1))[b]','x:factor(lag(g, 1))[b]','lag(d, 1)')
    np.testing.assert_allclose((*factor_iv.intercept_, *factor_iv.coef_[0]), expected_factor, atol=1e-12)
    np.testing.assert_allclose((*factor_wls.intercept_, *factor_wls.coef_[0]), wls_expected, atol=1e-12)
    with patch.object(fitting, '_call', side_effect=logical_only):
        assert factor_plan.fit_from_moments(factor_draw) == factor_states
        stage, other = factor_plan.fit_from_moments(factor_draw, first_stage=True)
        weighted_target = fitting._temporal_fit_plan(dp.LinearModel(weighted_formula, weight='w', **options),
                                                   factor_model._default_domain(None), None, projection=True)
        visible_wls = weighted_target.project_moments(factor_draw)
        assert visible_wls.noise.shares_draw(factor_draw.noise)
        assert weighted_target.fit_from_moments(visible_wls) == (factor_wls,)
        rejects(lambda: factor_plan.fit_from_moments(visible_wls))
    assert other is None and stage.response_names_ == ('lag(d, 1)',)
    np.testing.assert_allclose((*stage.intercept_, *stage.coef_[0]),
                               np.linalg.lstsq(Zf, lag1[:,3], rcond=None)[0], atol=1e-12)
    predicted = factor_iv.predict_temporal([(2,{'x': .25, 'g': 'a'})], [(1,{'d': .3, 'g': 'unknown'})])[0]
    np.testing.assert_allclose(predicted['value'], [1,.25,1,.25,.3] @ expected_factor, atol=1e-12)
    legacy = factor_model._fit_plan(_fit_space(factor_model._default_domain(None), None))
    assert bits(legacy.transformation(categorical_rows)) == bits(factor_plan.transformation(categorical_rows))
    for distance in (0,1,2):
        assert legacy.transformation.map(distance) == factor_plan.transformation.map(distance)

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
