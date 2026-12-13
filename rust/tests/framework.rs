use opendp::{core::Domain, domains::*, metrics::*, transformations::*, measurements::*, combinators::*, error::Fallible};

#[test]
fn heterogeneous_pipeline() -> Fallible<()> {
    let domain = VectorDomain::new(AtomDomain::new_closed((1_u64, 5))?).with_size(2);
    assert!(domain.member(&vec![2, 5])? && !domain.member(&vec![0, 5])?);
    let sum = make_bounded_sum(domain.clone(), SymmetricDistance, 3)?;
    assert_eq!(sum.invoke(&vec![2, 5])?, 5);
    assert_eq!(sum.map(&2)?, (6, 6));
    assert!(!sum.check(&2, &(7, 5))?);
    let (d, m) = sum.output_space()?;
    let clamp = make_clamp(d, m, 4)?;
    let capped = make_chain_tt(&clamp, &sum)?;
    let (d, m) = capped.output_space()?;
    assert_eq!(d.upper, Some(4));
    assert!(make_chain_tt(&clamp, &capped).is_err());
    let nz = make_nonzero(d, m)?;
    let private = make_chain_mt(&make_randomized_response_bool(0.5)?, &make_chain_tt(&nz, &capped)?)?;
    drop(sum);
    assert_eq!(private.input_space()?.0, domain);
    assert!(private.map(&1)?.allows(0., (0, 1))?);
    private.invoke(&vec![2, 5])?;
    assert!(private.invoke(&vec![0, 5]).is_err());
    Ok(())
}

#[test]
fn vector_noise() -> Fallible<()> {
    let domain = VectorDomain::new(AtomDomain::new_closed((-4_i16, 4))?).with_size(2);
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
fn count_laplace() -> Fallible<()> {
    let domain = VectorDomain::new(AtomDomain::<i64>::new_non_nan());
    let count = make_count::<_, i8>(domain, SymmetricDistance)?;
    assert_eq!(count.invoke(&vec![-1, 2, 2])?, 3);
    assert_eq!(count.invoke(&vec![0; 130])?, i8::MAX);
    assert!(count.check(&1, &1)?);
    let (d, m) = count.output_space()?;
    let private = make_chain_mt(&make_laplace(d, m, 2.)?, &count)?;
    assert!(private.map(&1)?.allows(0.5, (0, 1))?);
    Ok(())
}
