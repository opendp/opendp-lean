use opendp::{core::Domain, domains::*, metrics::*, transformations::*, measurements::*, combinators::*, error::Fallible};

#[test]
fn vector_noise() -> Fallible<()> {
    let domain = VectorDomain::new(IntDomain::new_closed((-4_i16, 4))?).with_size(2);
    let g = then_gaussian(2.).fix(domain.clone(), L2Distance::<f64>::default())?;
    assert_eq!(g.input_space()?, (domain.clone(), L2Distance::<f64>::default()));
    assert!(make_laplace(domain, L2Distance::<f64>::default(), 2.).is_err());
    let identity = make_identity(g.input_space()?.0, L2Distance::<f64>::default())?;
    let length = make_chain_mt(&g.postprocess(|v| v.len())?, &identity)?;
    let joint = length.pair(&make_chain_pm(|v| v.into_boxed_slice(), &g)?)?;
    let composed = make_composition(&[length, g.postprocess(|v| v.len())?])?;
    drop((g, identity));
    assert_eq!(composed.invoke(&vec![-4, 4])?, vec![2, 2]);
    assert!(joint.map(&2.)?.allows_zcdp((1, 1))?);
    let (a, b) = joint.invoke(&vec![-4, 4])?;
    assert_eq!((a, b.len()), (2, 2));
    Ok(())
}

#[test]
fn scalar_pipeline() -> Fallible<()> {
    let domain = IntDomain::new_closed((-4_i8, 4))?;
    let identity = then_identity().fix(domain.clone(), AbsoluteDistance::<u64>::default())?;
    let twice = make_chain_tt(&identity, &identity)?;
    assert_eq!(twice.invoke(&-4)?, -4);
    assert!(twice.check(&2, &2)? && !twice.check(&2, &1)?);
    let (d, m) = twice.output_space()?;
    assert_eq!(d, domain);
    assert!(d.member(&-4)? && !d.member(&5)?);
    let private = make_chain_mt(&make_laplace(d, m, 2.)?, &twice)?;
    assert!(private.check(&1, 0.5, (0, 1))?);
    assert!(private.invoke(&5).is_err());
    private.invoke(&-4)?;
    Ok(())
}

#[test]
fn packed_float_domain() -> Fallible<()> {
    let atom = FloatDomain::<f64>::new(Some((-1., 1.)), false)?;
    assert!(atom.member(&-1.)? && !atom.member(&f64::NAN)?);
    let domain = VectorDomain::new(atom).with_size(2);
    let t = make_identity(domain.clone(), LengthDistance)?;
    assert_eq!(t.input_space()?.0, domain);
    assert_eq!(t.invoke(&vec![-1., 1.])?, vec![-1., 1.]);
    assert!(!domain.member(&vec![0., 2.])?);
    Ok(())
}

#[test]
fn scalar_float_noise() -> Fallible<()> {
    let domain = FloatDomain::<f64>::new(Some((-1., 1.)), false)?;
    let metric = AbsoluteDistance::<f64>::default();
    let g = make_gaussian(domain.clone(), metric, 2.)?;
    assert_eq!(g.input_space()?, (domain, metric));
    assert!(g.map(&0.5)?.allows_zcdp((1, 32))?);
    assert!(!g.map(&0.5)?.allows_zcdp((1, 33))?);
    assert!(g.invoke(&0.75)?.is_finite());
    assert!(g.map(&f64::NAN).is_err());
    Ok(())
}

#[test]
fn integer_float_sensitivity() -> Fallible<()> {
    let domain = IntDomain::<i64>::default();
    let metric = AbsoluteDistance::<f32>::default();
    let g = make_gaussian(domain.clone(), metric, 2.)?;
    assert_eq!(g.input_space()?, (domain, metric));
    assert!(g.map(&1.75)?.allows_zcdp((1, 8))?);
    assert!(!g.map(&2.)?.allows_zcdp((1, 8))?);
    assert!(g.map(&f32::NAN).is_err());
    assert!(g.map(&-1.).is_err());
    let identity = make_identity(g.input_space()?.0, metric)?;
    assert!(identity.check(&1.5, &2.)?);
    assert!(identity.check(&1.75, &1.)?); // Integer adjacency uses the floor.
    assert!(!identity.check(&2., &1.5)?);
    Ok(())
}

#[test]
fn continuous_vector_gaussian() -> Fallible<()> {
    let domain = VectorDomain::new(FloatDomain::<f64>::new(Some((-4., 4.)), false)?).with_size(2);
    let metric = L2Distance::<i16>::default();
    let g = then_gaussian(2.).fix(domain.clone(), metric)?;
    assert_eq!(g.input_space()?, (domain, metric));
    assert!(g.map(&5)?.allows_zcdp((25, 8))?);
    assert!(!g.map(&5)?.allows_zcdp((3, 1))?);
    assert_eq!(g.invoke(&vec![3., -4.])?.len(), 2);
    Ok(())
}

#[test]
fn unsigned_vector_noise() -> Fallible<()> {
    let domain = VectorDomain::new(IntDomain::<u64>::default()).with_size(2);
    let g = make_gaussian(domain.clone(), L2Distance::<f64>::default(), 2.)?;
    assert_eq!(g.input_space()?.0, domain);
    assert!(g.map(&2.)?.allows_zcdp((1, 2))?);
    assert_eq!(g.invoke(&vec![0, u64::MAX])?.len(), 2);
    Ok(())
}

#[test]
fn incompatible_space() {
    assert!(make_identity(BoolDomain, L2Distance::<f64>::default()).is_err());
}

#[test]
fn typed_composition_failure() -> Fallible<()> {
    use opendp::error::Error;
    let a = make_identity(IntDomain::new_closed((-4_i8, 4))?, AbsoluteDistance::<u64>::default())?;
    let b = make_identity(IntDomain::new_closed((-5_i8, 5))?, AbsoluteDistance::<u64>::default())?;
    assert!(matches!(a.then(&b), Err(Error::DomainMismatch)));
    Ok(())
}

#[test]
fn binary32_noise() -> Fallible<()> {
    let atom = FloatDomain::<f32>::new(Some((-4., 4.)), false)?;
    let l = make_laplace(atom.clone(), AbsoluteDistance::<f64>::default(), 2.)?;
    assert_eq!(l.input_space()?.0, atom);
    assert!(l.check(&0.5, 0.25, (0, 1))?);
    let x: f32 = l.invoke(&0.5)?;
    assert!(x.is_finite());
    let domain = VectorDomain::new(atom).with_size(2);
    let g = make_gaussian(domain.clone(), L2Distance::<f64>::default(), 2.)?;
    assert_eq!(g.input_space()?.0, domain);
    assert!(g.map(&1.5)?.allows_zcdp((9, 32))?);
    assert!(!g.map(&1.5)?.allows_zcdp((9, 33))?);
    let xs: Vec<f32> = g.invoke(&vec![3., -4.])?;
    assert_eq!(xs.len(), 2);
    assert!(xs.iter().all(|x| x.is_finite()));
    Ok(())
}




#[test]
fn exponential_selection() -> Fallible<()> {
    let domain = VectorDomain::new(IntDomain::<u64>::default()).with_size(2);
    let metric = LInfDistance::<f64>::new(true);
    let select = then_noisy_max(1., true, SelectionAlgorithm::Exponential).fix(domain.clone(), metric)?;
    assert_eq!(select.input_space()?, (domain, metric));
    assert!(select.map(&1.5)?.allows_zcdp((1, 8))?);
    assert!(!select.map(&1.5)?.allows_zcdp((1, 9))?);
    assert!(select.invoke(&vec![u64::MAX, u64::MAX - 1])? < 2);
    Ok(())
}

#[test]
fn typed_adaptive_composition() -> Fallible<()> {
    use opendp::measures::PrivacyBudget::RenyiDP;
    let domain = IntDomain::<i64>::default();
    let metric = AbsoluteDistance::<u64>::default();
    let compositor = make_adaptive_composition(domain.clone(), metric, 1,
        vec![RenyiDP(4., 0.5, 0.), RenyiDP(4., 2., 0.)])?;
    assert!(RenyiDP(4., 2.5, 0.).allows(&compositor.map(&1)?)?);
    let q = compositor.invoke(&0)?;
    let expensive = make_gaussian(domain.clone(), metric, 1.)?;
    let cheap = make_gaussian(domain, metric, 2.)?.postprocess(|v| v.to_string())?;
    assert!(q.eval(&expensive).is_err());
    let _: String = q.eval(&cheap)?;
    let _: i64 = q.eval(&expensive)?;
    assert!(q.eval(&cheap).is_err());
    Ok(())
}

#[test]
fn typed_odometer() -> Fallible<()> {
    let domain = IntDomain::<i64>::default();
    let metric = AbsoluteDistance::<u64>::default();
    let odo = make_fully_adaptive_composition(domain.clone(), metric, Some(2))?;
    let q = odo.invoke(&0)?;
    let m = make_laplace(domain, metric, 2.)?;
    let _: i64 = q.eval(&m)?;
    assert!(q.privacy_loss(&1)?.fits(opendp::measures::PrivacyBudget::ApproxDP(0.5, 0.))?);
    assert!(q.privacy_loss(&2)?.fits(opendp::measures::PrivacyBudget::ApproxDP(1., 0.))?);
    assert!(q.privacy_loss(&3).is_err());
    assert!(odo.invoke(&0)?.privacy_loss(&2)?.fits(opendp::measures::PrivacyBudget::ApproxDP(0., 0.))?);
    Ok(())
}

#[test]
fn typed_privacy_filter() -> Fallible<()> {
    use opendp::measures::PrivacyBudget::ZCDP;
    let domain = IntDomain::<i64>::default();
    let metric = AbsoluteDistance::<u64>::default();
    let odo = make_fully_adaptive_composition(domain.clone(), metric, None)?;
    let filter = make_privacy_filter(odo, 1, ZCDP(0.625, 0.))?;
    let q = filter.invoke(&0)?;
    q.eval(&make_gaussian(domain, metric, 2.)?)?;
    assert_eq!(q.privacy_loss(&1)?.zcdp()?, 0.125);
    assert!(ZCDP(0.625, 0.).allows(&filter.map(&1)?)?);
    Ok(())
}

#[test]
fn typed_thresholded_map() -> Fallible<()> {
    use std::collections::BTreeMap;
    let domain = MapDomain::new(IntDomain::new_closed((0_u16, 9))?, IntDomain::<i8>::default());
    let metric = L01InfDistance::<f64>::default();
    let identity = make_identity(domain.clone(), metric)?;
    assert_eq!(identity.input_space()?, (domain.clone(), metric));
    let data = BTreeMap::from([(1, 4), (5, 0), (9, 3)]);
    assert_eq!(identity.invoke(&data)?, data);
    assert_eq!(identity.map(&(2, 3.5, 2.))?, (2, 3.5, 2.));
    assert!(!identity.check(&(2, 3.5, 2.), &(2, 4., 1.))?);
    assert!(identity.check(&(2, 3.5, 2.), &(2, f64::INFINITY, 2.))?);
    assert!(identity.map(&(2, 3.5, f64::NAN)).is_err());
    let zero = then_laplace_threshold(0., 3_i8).fix(domain.clone(), metric)?;
    assert_eq!(zero.input_space()?, (domain.clone(), metric));
    assert_eq!(zero.invoke(&data)?, BTreeMap::from([(1, 4)]));
    assert!(zero.check(&(0, 10., 10.), 0., (0, 1))?);
    let private = make_laplace_threshold(domain, metric, 2., 4_i8)?;
    assert!(private.check(&(2, 3., 2.), 1.5, (1, 2))?);
    assert!(private.invoke(&BTreeMap::new())?.is_empty());
    Ok(())
}

#[test]
fn typed_gaussian_threshold() -> Fallible<()> {
    use opendp::measures::PrivacyBudget::ZCDP;
    use std::collections::BTreeMap;
    let domain = MapDomain::new(IntDomain::<u16>::default(), IntDomain::<i8>::default());
    let metric = L02InfDistance::<f64>::default();
    let zero = then_gaussian_threshold(0., -3_i8).fix(domain.clone(), metric)?;
    assert_eq!(zero.invoke(&BTreeMap::from([(1, -4), (2, -3), (3, 4)]))?,
        BTreeMap::from([(1, -4)]));
    let g = make_gaussian_threshold(domain, metric, 2., 5_i8)?;
    assert!(ZCDP(0.25, 0.1).allows(&g.map(&(2, 1.5, 1.))?)?);
    assert!(g.invoke(&BTreeMap::new())?.is_empty());
    Ok(())
}

#[test]
fn typed_float_map_interchange() -> Fallible<()> {
    use std::collections::BTreeMap;
    let domain = MapDomain::new(IntDomain::<u16>::default(), FloatDomain::<f32>::default());
    let metric = L02InfDistance::<f64>::default();
    let id = make_identity(domain.clone(), metric)?;
    assert_eq!(id.input_space()?, (domain, metric));
    let data = BTreeMap::from([(1, -2.5), (9, 0.5)]);
    assert_eq!(id.invoke(&data)?, data);
    Ok(())
}

#[test]
fn typed_private_candidate_selection() -> Fallible<()> {
    use std::{cell::Cell, rc::Rc};
    let calls = Rc::new(Cell::new(0));
    let observed = calls.clone();
    let base = make_laplace(IntDomain::<i64>::default(), AbsoluteDistance::<u64>::default(), 2.)?;
    let scored = base.postprocess(move |x| {
        observed.set(observed.get() + 1);
        (2., Box::new(x.to_string()))
    })?;
    let selected = make_select_private_candidate_at_least(
        &scored, 3., 2., Repetitions::NegativeBinomial { eta: 1. })?;
    assert!(selected.check(&1, 1., (0, 1))?);
    assert_eq!(selected.invoke(&0)?.unwrap().0, 2.);
    assert_eq!(calls.get(), 1);
    let best = make_select_private_candidate_best(
        &scored, 1., Repetitions::NegativeBinomial { eta: 1. })?;
    assert!(best.check(&1, 0.5, (0, 1))?);
    assert_eq!(best.invoke(&0)?.unwrap().0, 2.);
    assert_eq!(calls.get(), 2);
    Ok(())
}

#[test]
fn typed_continuous_threshold() -> Fallible<()> {
    use opendp::measures::PrivacyBudget::ZCDP;
    use std::collections::BTreeMap;
    let domain = MapDomain::new(IntDomain::<u16>::default(), FloatDomain::<f32>::default());
    let metric = L02InfDistance::<f64>::default();
    let zero = then_gaussian_threshold(0., -2.5_f32).fix(domain.clone(), metric)?;
    assert_eq!(zero.invoke(&BTreeMap::from([(1, -3.), (2, -2.5), (3, -0.), (4, f32::NEG_INFINITY)]))?,
        BTreeMap::from([(1, -3.), (4, f32::NEG_INFINITY)]));
    let g = make_gaussian_threshold(domain, metric, 2., 8_f32)?;
    assert!(ZCDP(0.28125, 0.01).allows(&g.map(&(2, 1.5, 1.))?)?);
    assert!(g.invoke(&BTreeMap::new())?.is_empty());
    Ok(())
}


#[test]
fn canonical_scalar_noise() -> Fallible<()> {
    let domain = FloatDomain::<f64>::new(None, false)?;
    let metric = AbsoluteDistance::<f64>::default();
    let specification = make_laplace(domain.clone(), metric, 1.)?.map(&1.)?;
    let m = make_canonical_noise(domain.clone(), metric, 1., &specification)?;
    assert!(m.map(&0.)?.allows(0., (0, 1))?);
    assert!(m.map(&1.)?.allows(1., (0, 1))?);
    assert!(!m.map(&2.)?.allows(1., (0, 1))?);
    assert!(m.invoke(&0.)?.is_finite());
    let zero = make_canonical_noise(domain, metric, 0., &specification)?;
    assert_eq!(zero.invoke(&f64::INFINITY)?, f64::MAX);
    Ok(())
}
