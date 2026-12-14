use opendp::{domains::AtomDomain, metrics::AbsoluteDistance, measurements::make_canonical_noise, measures::PrivacyGuarantee, error::Fallible};

use std::{hint::black_box, time::Instant};

fn main() -> Fallible<()> {
    for epsilon in [1.0_f64, 0.125, 0.001, 0.000001] {
        let start = Instant::now();
        let m = make_canonical_noise(
            AtomDomain::new_non_nan(),
            AbsoluteDistance::default(),
            1.0,
            PrivacyGuarantee::new().with_approx_dp(epsilon, 0.0)?,
        )?;
        let setup = start.elapsed().as_nanos();
        for _ in 0..20 {
            black_box(m.invoke(&0.0)?);
        }
        for trial in 0..3 {
            let start = Instant::now();
            let mut checksum = 0_u64;
            for _ in 0..1000 {
                let value = black_box(m.invoke(&0.0)?);
                assert!(value.is_finite());
                checksum ^= value.to_bits();
            }
            println!("epsilon={epsilon} trial={trial} setup_ns={setup} ns/draw={} checksum={checksum}", start.elapsed().as_nanos()/1000);
        }
    }
    Ok(())
}
