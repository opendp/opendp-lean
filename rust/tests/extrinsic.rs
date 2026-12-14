#![cfg(feature = "honest-but-curious")]
use opendp::*;
use std::rc::Rc;

fn number(x: &ExtrinsicObject) -> Fallible<u64> {
    x.downcast_ref::<u64>().copied().ok_or(Error::Type)
}

#[test]
fn native_host_descriptors() -> Fallible<()> {
    let d = user_domain("count", ExtrinsicObject::new(()), |x| Ok(number(x).is_ok()))?;
    let m = user_distance("radius", ExtrinsicObject::new(()), |a, b| Ok(number(a)? <= number(b)?))?;
    let x = ExtrinsicObject::new(7u64);
    assert!(d.member(&x)?);
    assert!(!d.member(&ExtrinsicObject::new("not a count"))?);
    let id = make_identity(d.clone(), m.clone())?;
    assert_eq!(id.input_space()?, (d.clone(), m.clone()));
    assert_eq!(number(&id.then(&id)?.invoke(&x)?)?, 7);
    assert!(id.check(&ExtrinsicObject::new(1u64), &ExtrinsicObject::new(2u64))?);
    assert!(!id.check(&ExtrinsicObject::new(2u64), &ExtrinsicObject::new(1u64))?);
    let other = user_domain("count", ExtrinsicObject::new(()), |_| Ok(true))?;
    let wrong = make_identity(other, m.clone())?;
    assert!(matches!(id.then(&wrong), Err(Error::DomainMismatch)));
    let t = make_user_transformation(d, m, IntDomain::<u64>::default(),
        AbsoluteDistance::<u64>::default(), number, number)?;
    assert_eq!(id.then(&t)?.invoke(&x)?, 7);
    Ok(())
}

#[test]
fn host_release_and_queryable() -> Fallible<()> {
    let domain = IntDomain::<u64>::default();
    let metric = AbsoluteDistance::<u64>::default();
    let object = Rc::new("public release");
    let weak = Rc::downgrade(&object);
    let m = make_user_measurement(domain.clone(), metric,
        move |_| Ok(ExtrinsicObject::new(object.clone())),
        |_| PrivacyGuarantee::empty()?.with_approx_dp(0., 0.))?;
    let pair = m.pair(&m)?;
    let scored = m.postprocess(|x| (2., x))?;
    let selected = make_select_private_candidate_best(&scored, 1., Repetitions::Geometric)?;
    let (score, candidate) = selected.invoke(&0)?.ok_or(Error::FFI)?;
    assert_eq!(score, 2.);
    drop((scored, selected, m));
    let (a, b) = pair.invoke(&0)?;
    assert!(Rc::ptr_eq(a.downcast_ref::<Rc<&str>>().unwrap(),
                       b.downcast_ref::<Rc<&str>>().unwrap()));
    assert!(Rc::ptr_eq(a.downcast_ref::<Rc<&str>>().unwrap(),
                       candidate.downcast_ref::<Rc<&str>>().unwrap()));
    drop((a, b, candidate, pair));
    assert!(weak.upgrade().is_none());

    let m = make_user_measurement(domain.clone(), metric, |_| {
        let mut queries = 0u64;
        new_queryable(move |query| {
            if number(query)? == 0 { return Err(Error::Callback); }
            queries += 1;
            Ok(ExtrinsicObject::new(queries))
        })
    }, |_| PrivacyGuarantee::empty()?.with_approx_dp(0., 0.))?;
    let q = m.invoke(&0)?;
    assert!(matches!(UserQueryable::unpack(&1u64.pack()?), Err(Error::Type)));
    assert_eq!(number(&q.eval(&ExtrinsicObject::new(1u64))?)?, 1);
    assert!(matches!(q.eval(&ExtrinsicObject::new(0u64)), Err(Error::Callback)));
    assert_eq!(number(&q.eval(&ExtrinsicObject::new(1u64))?)?, 2);
    let odometer = make_fully_adaptive_composition(domain.clone(), metric, None)?;
    let (left, right) = odometer.invoke(&0)?.eval(&m.pair(&m)?)?;
    assert_eq!(number(&left.eval(&ExtrinsicObject::new(1u64))?)?, 1);
    assert_eq!(number(&left.eval(&ExtrinsicObject::new(1u64))?)?, 2);
    assert_eq!(number(&right.eval(&ExtrinsicObject::new(1u64))?)?, 1);
    let parent = make_adaptive_composition(domain, metric, 1, vec![PrivacyBudget::ApproxDP(0., 0.)])?;
    let child = parent.invoke(&0)?.eval(&m)?;
    assert_eq!(number(&child.eval(&ExtrinsicObject::new(1u64))?)?, 1);
    Ok(())
}
