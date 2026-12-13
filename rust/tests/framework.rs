use opendp::{core::Domain, domains::*, metrics::*, transformations::*, measurements::*, combinators::*, error::Fallible};

#[test]
fn vector_noise() -> Fallible<()> {
    let domain = VectorDomain::new(IntDomain::new_closed((-4_i16, 4))?).with_size(2);
    let g = then_gaussian(2.).fix(domain.clone(), L2Distance::default())?;
    assert_eq!(g.input_space()?, (domain.clone(), L2Distance::default()));
    assert!(make_laplace(domain, L2Distance::default(), 2.).is_err());
    let joint = g.pair(&g)?;
    assert!(joint.map(&2.)?.allows_zcdp((1, 1))?);
    let (a, b) = joint.invoke(&vec![-4, 4])?;
    assert_eq!((a.len(), b.len()), (2, 2));
    Ok(())
}

#[test]
fn scalar_pipeline() -> Fallible<()> {
    let domain = IntDomain::new_closed((-4_i8, 4))?;
    let identity = then_identity().fix(domain.clone(), AbsoluteDistance::default())?;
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
    let atom = FloatDomain::new(Some((-1., 1.)), false)?;
    assert!(atom.member(&-1.)? && !atom.member(&f64::NAN)?);
    let domain = VectorDomain::new(atom).with_size(2);
    let t = make_identity(domain.clone(), LengthDistance)?;
    assert_eq!(t.input_space()?.0, domain);
    assert_eq!(t.invoke(&vec![-1., 1.])?, vec![-1., 1.]);
    assert!(!domain.member(&vec![0., 2.])?);
    Ok(())
}
