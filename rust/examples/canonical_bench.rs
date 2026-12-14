use opendp::{domains::*, metrics::*, measurements::*, error::Fallible};

use std::{hint::black_box, time::Instant};

fn main() -> Fallible<()> {
    for epsilon in [1.0_f64, 0.125, 0.001, 0.000001] {
        let start = Instant::now();
        let domain = FloatDomain::<f64>::new(None, false)?;
        let metric = AbsoluteDistance::<f64>::default();
        let specification = make_laplace(domain.clone(), metric, 1.0/epsilon)?.map(&1.0)?;
        let m = make_canonical_noise(domain, metric, 1.0, &specification)?;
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
