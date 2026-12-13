//! Typed framework handles over the checked native Lean backend.
//! Handles remain thread-local at this boundary; native computations are immutable.

use std::{marker::PhantomData, ptr::NonNull, sync::OnceLock};

#[allow(dead_code, non_camel_case_types)]
mod ffi { include!(concat!(env!("OUT_DIR"), "/bindings.rs")); }
use ffi::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Error;
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("native OpenDP operation failed")
    }
}
impl std::error::Error for Error {}
pub type Fallible<T> = std::result::Result<T, Error>;
pub type Result<T> = Fallible<T>;

fn native<T>(f: impl FnOnce() -> T) -> Result<T> {
    static INIT: OnceLock<bool> = OnceLock::new();
    if !*INIT.get_or_init(|| unsafe {
        let ok = odp_init() == 0;
        odp_thread_detach();
        ok
    }) { return Err(Error); }
    struct Attached;
    impl Drop for Attached {
        fn drop(&mut self) { unsafe { odp_thread_detach() } }
    }
    unsafe { odp_thread_attach() };
    let _attached = Attached;
    Ok(f())
}

macro_rules! handle {
    ($name:ident, $raw:ident, $free:ident) => {
        #[doc(hidden)]
        pub struct $name(NonNull<$raw>);
        impl $name {
            fn new(p: *mut $raw) -> Result<Self> {
                NonNull::new(p).map(Self).ok_or(Error)
            }
            fn ptr(&self) -> *const $raw { self.0.as_ptr() }
        }
        impl Drop for $name {
            fn drop(&mut self) { let _ = native(|| unsafe { $free(self.ptr()) }); }
        }
    };
}
handle!(Value, odp_value, odp_value_free);
handle!(NativeSpace, odp_space, odp_space_free);
handle!(NativeTransformation, odp_dynamic, odp_dyn_free);
handle!(NativeMeasurement, odp_measurement, odp_measure_free);

fn status(f: impl FnOnce(*mut u64) -> i32) -> Result<u64> {
    let mut out = 0;
    if native(|| f(&mut out))? == 0 { Ok(out) } else { Err(Error) }
}
fn value(f: impl FnOnce() -> *mut odp_value) -> Result<Value> {
    Value::new(native(f)?)
}

mod sealed { pub trait Sealed {} }

/// Supported lossless fixed-width interchange types. Not user-extensible.
pub trait Carrier: sealed::Sealed + Sized {
    #[doc(hidden)] fn pack(&self) -> Result<Value>;
    #[doc(hidden)] fn unpack(v: &Value) -> Result<Self>;
}
macro_rules! scalar {
    ($ty:ty, $pack:ident, $get:ident, $arg:expr, $decode:expr) => {
        impl sealed::Sealed for $ty {}
        impl Carrier for $ty {
            fn pack(&self) -> Result<Value> { value(|| unsafe { $pack(($arg)(*self)) }) }
            fn unpack(v: &Value) -> Result<Self> {
                Ok(($decode)(status(|out| unsafe { $get(v.ptr(), out) })?))
            }
        }
    };
}
scalar!(u64, odp_value_nat, odp_value_as_nat, |x: u64| x, |x: u64| x);
/// The supported signed machine carriers share the same native Int encoding.
pub trait SignedCarrier: Carrier + Copy + Default + PartialOrd + std::fmt::Debug + 'static {
    #[doc(hidden)] const WIDTH: u8;
    #[doc(hidden)] fn word(self) -> u64;
}
macro_rules! signed_scalar {
    ($ty:ty, $width:expr) => {
        impl sealed::Sealed for $ty {}
        impl SignedCarrier for $ty {
            const WIDTH: u8 = $width;
            fn word(self) -> u64 { self as i64 as u64 }
        }
        impl Carrier for $ty {
            fn pack(&self) -> Result<Value> {
                value(|| unsafe { odp_value_int64_bits(self.word()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                let word = status(|out| unsafe { odp_value_as_int64_bits(v.ptr(), out) })?;
                <$ty>::try_from(word as i64).map_err(|_| Error)
            }
        }
    };
}
signed_scalar!(i8, 8);
signed_scalar!(i16, 16);
signed_scalar!(i32, 32);
signed_scalar!(i64, 64);
scalar!(bool, odp_value_bool, odp_value_as_bool, |x: bool| x as u8, |x: u64| x != 0);
scalar!(f64, odp_value_radius, odp_value_as_radius, f64::to_bits, f64::from_bits);

macro_rules! vector {
    ($ty:ty, $word:ty, $pack:ident, $copy:ident, $len:ident) => {
        impl sealed::Sealed for Vec<$ty> {}
        impl Carrier for Vec<$ty> {
            fn pack(&self) -> Result<Value> {
                value(|| unsafe { $pack(self.as_ptr().cast::<$word>(), self.len()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                let n = usize::try_from(status(|out| unsafe { $len(v.ptr(), out) })?).map_err(|_| Error)?;
                let mut xs = vec![0 as $ty; n];
                if native(|| unsafe { $copy(v.ptr(), xs.as_mut_ptr().cast::<$word>(), n) })? != 0 {
                    return Err(Error);
                }
                Ok(xs)
            }
        }
    };
}
vector!(u64, u64, odp_value_nat64_array, odp_value_copy_nat64_array, odp_value_integer_list_len);
vector!(i64, u64, odp_value_int64_array, odp_value_copy_int64_array, odp_value_integer_list_len);
macro_rules! signed_vector {
    ($ty:ty) => {
        impl sealed::Sealed for Vec<$ty> {}
        impl Carrier for Vec<$ty> {
            fn pack(&self) -> Result<Value> {
                let words: Vec<u64> = self.iter().map(|x| x.word()).collect();
                value(|| unsafe { odp_value_int64_array(words.as_ptr(), words.len()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                let words = Vec::<i64>::unpack(v)?;
                words.into_iter().map(|x| <$ty>::try_from(x).map_err(|_| Error)).collect()
            }
        }
    };
}
signed_vector!(i8);
signed_vector!(i16);
signed_vector!(i32);
vector!(f64, f64, odp_value_array, odp_value_copy_array, odp_value_array_len);
impl<A: Carrier, B: Carrier> sealed::Sealed for (A, B) {}
impl<A: Carrier, B: Carrier> Carrier for (A, B) {
    fn pack(&self) -> Result<Value> {
        let a = self.0.pack()?;
        let b = self.1.pack()?;
        value(|| unsafe { odp_value_pair(a.ptr(), b.ptr()) })
    }
    fn unpack(v: &Value) -> Result<Self> {
        let a = value(|| unsafe { odp_value_first(v.ptr()) })?;
        let b = value(|| unsafe { odp_value_second(v.ptr()) })?;
        Ok((A::unpack(&a)?, B::unpack(&b)?))
    }
}

/// The native metric-space descriptor determines the carrier.
pub trait Domain: sealed::Sealed + Clone + PartialEq + std::fmt::Debug + Sized {
    type Carrier: Carrier;
    fn member(&self, value: &Self::Carrier) -> Fallible<bool>;
    #[doc(hidden)] fn read(s: &NativeSpace) -> Result<Self>;
}
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AtomDomain<T> { pub lower: Option<T>, pub upper: Option<T> }
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VectorDomain<D: Domain> { pub element_domain: D, pub size: Option<usize> }
impl<D: Domain> VectorDomain<D> {
    pub fn new(element_domain: D) -> Self { Self { element_domain, size: None } }
    pub fn with_size(mut self, size: usize) -> Self { self.size = Some(size); self }
    pub fn without_size(mut self) -> Self { self.size = None; self }
}
impl<T: PartialOrd> AtomDomain<T> {
    pub fn new_non_nan() -> Self { Self { lower: None, upper: None } }
    pub fn new_closed((lower, upper): (T, T)) -> Fallible<Self> {
        if !(lower <= upper) { return Err(Error); }
        Ok(Self { lower: Some(lower), upper: Some(upper) })
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FloatArrayDomain;

fn optional<T: Carrier>(f: impl FnOnce() -> *mut odp_value) -> Result<Option<T>> {
    let p = native(f)?;
    if p.is_null() { Ok(None) } else { Ok(Some(T::unpack(&Value::new(p)?)?)) }
}
impl<T: Carrier> sealed::Sealed for AtomDomain<T> {}
impl<T: Carrier + PartialOrd + Clone + std::fmt::Debug> Domain for AtomDomain<T> {
    type Carrier = T;
    fn member(&self, value: &T) -> Fallible<bool> {
        Ok(self.lower.as_ref().map_or(true, |lo| lo <= value) && self.upper.as_ref().map_or(true, |hi| value <= hi))
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        Ok(Self { lower: optional(|| unsafe { odp_space_lower(s.ptr()) })?,
                  upper: optional(|| unsafe { odp_space_upper(s.ptr()) })? })
    }
}
impl<D: Domain> sealed::Sealed for VectorDomain<D> {}
impl<D: Domain> Domain for VectorDomain<D> where Vec<D::Carrier>: Carrier {
    type Carrier = Vec<D::Carrier>;
    fn member(&self, value: &Self::Carrier) -> Fallible<bool> {
        if self.size.is_some_and(|n| n != value.len()) { return Ok(false); }
        for x in value {
            if !self.element_domain.member(x)? { return Ok(false); }
        }
        Ok(true)
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        let size: Option<u64> = optional(|| unsafe { odp_space_size(s.ptr()) })?;
        Ok(Self { element_domain: D::read(s)?,
                  size: size.map(usize::try_from).transpose().map_err(|_| Error)? })
    }
}
impl sealed::Sealed for FloatArrayDomain {}
impl Domain for FloatArrayDomain {
    type Carrier = Vec<f64>;
    fn member(&self, _: &Vec<f64>) -> Fallible<bool> { Ok(true) }
    fn read(_: &NativeSpace) -> Result<Self> { Ok(Self) }
}

pub trait Metric: sealed::Sealed + Default + Clone + PartialEq + std::fmt::Debug {
    type Distance: Carrier;
    #[doc(hidden)] fn allows(actual: &Self::Distance, bound: &Self::Distance) -> bool;
}
macro_rules! metric {
    ($name:ident, $distance:ty) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
        pub struct $name;
        impl sealed::Sealed for $name {}
        impl Metric for $name {
            type Distance = $distance;
            fn allows(actual: &Self::Distance, bound: &Self::Distance) -> bool { actual <= bound }
        }
    }
}
macro_rules! numeric_metric {
    ($name:ident) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
        pub struct $name<Q = u64>(PhantomData<fn() -> Q>);
        impl<Q> sealed::Sealed for $name<Q> {}
        impl Metric for $name<u64> {
            type Distance = u64;
            fn allows(actual: &u64, bound: &u64) -> bool { actual <= bound }
        }
    };
}
numeric_metric!(AbsoluteDistance);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DirectionalDistance;
impl sealed::Sealed for DirectionalDistance {}
impl Metric for DirectionalDistance {
    type Distance = (u64, u64);
    fn allows(actual: &Self::Distance, bound: &Self::Distance) -> bool {
        actual.0 <= bound.0 && actual.1 <= bound.1
    }
}
metric!(LengthDistance, u64);
metric!(SymmetricDistance, u64);
numeric_metric!(L1Distance);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct L2Distance<Q = f64>(PhantomData<fn() -> Q>);
impl<Q> sealed::Sealed for L2Distance<Q> {}
impl Metric for L2Distance<f64> {
    type Distance = f64;
    fn allows(actual: &f64, bound: &f64) -> bool {
        bound.is_finite() && *bound >= 0. && actual <= bound
    }
}
metric!(DiscreteDistance, bool);

struct Space<D: Domain, M: Metric>(NativeSpace, PhantomData<(D, M)>);
impl<D: Domain, M: Metric> Space<D, M> {
    fn from_raw(p: *mut odp_space) -> Result<Self> { Ok(Self(NativeSpace::new(p)?, PhantomData)) }
    pub fn new(domain: D, metric: M) -> Result<Self> where D: SupportedSpace<M> {
        Ok(Self(domain.into_native_space(metric)?, PhantomData))
    }
    pub fn domain(&self) -> Result<D> { D::read(&self.0) }
    pub fn metric(&self) -> M { M::default() }
}

/// Only supported descriptor pairs can construct native spaces.
pub trait SupportedSpace<M: Metric>: Domain {
    #[doc(hidden)] fn into_native_space(self, metric: M) -> Result<NativeSpace>;
}
fn flags<T>(d: &AtomDomain<T>) -> u8 {
    u8::from(d.lower.is_some()) + 2 * u8::from(d.upper.is_some())
}
macro_rules! nat_space {
    ($metric:ty, $directional:expr) => {
        impl SupportedSpace<$metric> for AtomDomain<u64> {
            fn into_native_space(self, _: $metric) -> Result<NativeSpace> {
                NativeSpace::new(native(|| unsafe {
                    odp_space_nat($directional, flags(&self), self.lower.unwrap_or(0), self.upper.unwrap_or(0))
                })?)
            }
        }
    };
}
nat_space!(AbsoluteDistance, 0);
nat_space!(DirectionalDistance, 1);
impl<T: SignedCarrier> SupportedSpace<AbsoluteDistance> for AtomDomain<T> {
    fn into_native_space(self, _: AbsoluteDistance) -> Result<NativeSpace> {
        NativeSpace::new(native(|| unsafe {
            odp_space_int(T::WIDTH, flags(&self), self.lower.unwrap_or_default().word(),
                self.upper.unwrap_or_default().word())
        })?)
    }
}
impl SupportedSpace<SymmetricDistance> for VectorDomain<AtomDomain<u64>> {
    fn into_native_space(self, _: SymmetricDistance) -> Result<NativeSpace> {
        let d = self.element_domain;
        NativeSpace::new(native(|| unsafe {
            odp_space_nat_vector(flags(&d) + 4 * u8::from(self.size.is_some()),
                d.lower.unwrap_or(0), d.upper.unwrap_or(0), self.size.unwrap_or(0) as u64)
        })?)
    }
}
macro_rules! int_vector_space {
    ($metric:ty, $squared:expr) => {
        impl<T: SignedCarrier> SupportedSpace<$metric> for VectorDomain<AtomDomain<T>>
        where Vec<T>: Carrier {
            fn into_native_space(self, _: $metric) -> Result<NativeSpace> {
                let d = self.element_domain;
                NativeSpace::new(native(|| unsafe {
                    odp_space_int_vector($squared, T::WIDTH, flags(&d) + 4 * u8::from(self.size.is_some()),
                        d.lower.unwrap_or_default().word(), d.upper.unwrap_or_default().word(),
                        self.size.unwrap_or(0) as u64)
                })?)
            }
        }
    };
}
int_vector_space!(L1Distance, 0);
int_vector_space!(L2Distance, 1);
int_vector_space!(SymmetricDistance, 2);
impl SupportedSpace<DiscreteDistance> for AtomDomain<bool> {
    fn into_native_space(self, _: DiscreteDistance) -> Result<NativeSpace> {
        if self.lower.is_some() || self.upper.is_some() { return Err(Error); }
        NativeSpace::new(native(|| unsafe { odp_space_bool() })?)
    }
}
impl SupportedSpace<LengthDistance> for FloatArrayDomain {
    fn into_native_space(self, _: LengthDistance) -> Result<NativeSpace> {
        NativeSpace::new(native(|| unsafe { odp_space_f64_array() })?)
    }
}

/// Type parameters describe the actual native input/output metric spaces.
pub struct Transformation<DI: Domain, MI: Metric, DO: Domain, MO: Metric>(
    NativeTransformation, PhantomData<(DI, MI, DO, MO)>);
impl<DI: Domain, MI: Metric, DO: Domain, MO: Metric> Transformation<DI, MI, DO, MO> {
    fn from_raw(p: *mut odp_dynamic) -> Result<Self> { Ok(Self(NativeTransformation::new(p)?, PhantomData)) }
    pub fn input_space(&self) -> Fallible<(DI, MI)> {
        let s = Space::<DI, MI>::from_raw(native(|| unsafe { odp_dyn_input_space(self.0.ptr()) })?)?;
        Ok((s.domain()?, s.metric()))
    }
    pub fn output_space(&self) -> Fallible<(DO, MO)> {
        let s = Space::<DO, MO>::from_raw(native(|| unsafe { odp_dyn_output_space(self.0.ptr()) })?)?;
        Ok((s.domain()?, s.metric()))
    }
    pub fn check(&self, d_in: &MI::Distance, d_out: &MO::Distance) -> Fallible<bool> {
        Ok(MO::allows(&self.map(d_in)?, d_out))
    }
    pub fn invoke(&self, arg: &DI::Carrier) -> Result<DO::Carrier> {
        let arg = arg.pack()?;
        DO::Carrier::unpack(&value(|| unsafe { odp_dyn_invoke(self.0.ptr(), arg.ptr()) })?)
    }
    pub fn map(&self, d: &MI::Distance) -> Result<MO::Distance> {
        let d = d.pack()?;
        MO::Distance::unpack(&value(|| unsafe { odp_dyn_map(self.0.ptr(), d.ptr()) })?)
    }
    pub fn then<D: Domain, M: Metric>(&self, next: &Transformation<DO, MO, D, M>)
        -> Result<Transformation<DI, MI, D, M>> {
        Transformation::from_raw(native(|| unsafe { odp_dyn_chain(self.0.ptr(), next.0.ptr()) })?)
    }
    pub fn then_measurement<T: Carrier>(&self, next: &Measurement<DO, MO, T>)
        -> Result<Measurement<DI, MI, T>> {
        Measurement::from_raw(native(|| unsafe { odp_then_measurement(self.0.ptr(), next.0.ptr()) })?)
    }
}

pub struct Measurement<D: Domain, M: Metric, T: Carrier>(
    NativeMeasurement, PhantomData<(D, M, T)>);
impl<D: Domain, M: Metric, T: Carrier> Measurement<D, M, T> {
    fn from_raw(p: *mut odp_measurement) -> Result<Self> { Ok(Self(NativeMeasurement::new(p)?, PhantomData)) }
    pub fn input_space(&self) -> Fallible<(D, M)> {
        let s = Space::<D, M>::from_raw(native(|| unsafe { odp_measure_input_space(self.0.ptr()) })?)?;
        Ok((s.domain()?, s.metric()))
    }
    pub fn invoke(&self, arg: &D::Carrier) -> Result<T> {
        let arg = arg.pack()?;
        T::unpack(&value(|| unsafe { odp_measure_invoke(self.0.ptr(), arg.ptr()) })?)
    }
    pub fn map(&self, d: &M::Distance) -> Result<PrivacyGuarantee> {
        let d = d.pack()?;
        Ok(PrivacyGuarantee(value(|| unsafe { odp_measure_map(self.0.ptr(), d.ptr()) })?))
    }
    pub fn pair<U: Carrier>(&self, other: &Measurement<D, M, U>)
        -> Result<Measurement<D, M, (T, U)>> {
        Measurement::from_raw(native(|| unsafe { odp_measure_pair(self.0.ptr(), other.0.ptr()) })?)
    }
}
pub struct PrivacyGuarantee(Value);
impl PrivacyGuarantee {
    pub fn allows(&self, epsilon: f64, delta: (u64, u64)) -> Result<bool> {
        Ok(status(|out| unsafe { odp_guarantee_allows(self.0.ptr(), epsilon.to_bits(), delta.0, delta.1, out) })? != 0)
    }
    pub fn allows_zcdp(&self, rho: (u64, u64)) -> Result<bool> {
        Ok(status(|out| unsafe { odp_guarantee_allows_zcdp(self.0.ptr(), rho.0, rho.1, out) })? != 0)
    }
}

pub fn make_identity<D: Domain + SupportedSpace<M>, M: Metric>(input_domain: D, input_metric: M)
    -> Fallible<Transformation<D, M, D, M>> {
    let space = Space::new(input_domain, input_metric)?;
    Transformation::from_raw(native(|| unsafe { odp_space_identity(space.0.ptr()) })?)
}
pub fn make_count<TIA, TO>(input_domain: VectorDomain<AtomDomain<TIA>>, input_metric: SymmetricDistance)
    -> Fallible<Transformation<VectorDomain<AtomDomain<TIA>>, SymmetricDistance, AtomDomain<TO>, AbsoluteDistance>>
where
    TIA: Carrier + PartialOrd + Clone + std::fmt::Debug,
    TO: SignedCarrier,
    VectorDomain<AtomDomain<TIA>>: SupportedSpace<SymmetricDistance>,
{
    let space = Space::new(input_domain, input_metric)?;
    Transformation::from_raw(native(|| unsafe { odp_make_count(space.0.ptr(), TO::WIDTH) })?)
}
pub fn make_bounded_sum(input_domain: VectorDomain<AtomDomain<u64>>, input_metric: SymmetricDistance, upper: u64)
    -> Fallible<Transformation<VectorDomain<AtomDomain<u64>>, SymmetricDistance, AtomDomain<u64>, DirectionalDistance>> {
    let space = Space::new(input_domain, input_metric)?;
    Transformation::from_raw(native(|| unsafe { odp_make_bounded_sum(space.0.ptr(), upper) })?)
}
pub fn make_clamp(input_domain: AtomDomain<u64>, input_metric: DirectionalDistance, upper: u64)
    -> Fallible<Transformation<AtomDomain<u64>, DirectionalDistance, AtomDomain<u64>, DirectionalDistance>> {
    let space = Space::new(input_domain, input_metric)?;
    Transformation::from_raw(native(|| unsafe { odp_make_clamp(space.0.ptr(), upper) })?)
}
pub fn make_nonzero(input_domain: AtomDomain<u64>, input_metric: DirectionalDistance)
    -> Fallible<Transformation<AtomDomain<u64>, DirectionalDistance, AtomDomain<bool>, DiscreteDistance>> {
    let space = Space::new(input_domain, input_metric)?;
    Transformation::from_raw(native(|| unsafe { odp_make_nonzero(space.0.ptr()) })?)
}
pub fn make_laplace<D: Domain + SupportedSpace<M>, M: Metric>(input_domain: D, input_metric: M, scale: f64)
    -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe { odp_make_laplace(space.0.ptr(), scale.to_bits()) })?)
}
pub fn make_gaussian<D: Domain + SupportedSpace<M>, M: Metric>(input_domain: D, input_metric: M, scale: f64)
    -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe { odp_make_gaussian(space.0.ptr(), scale.to_bits()) })?)
}
pub fn make_randomized_response_bool(prob: f64)
    -> Fallible<Measurement<AtomDomain<bool>, DiscreteDistance, bool>> {
    Measurement::from_raw(native(|| unsafe { odp_make_rr(prob.to_bits()) })?)
}

pub struct PartialTransformation<DI: Domain, MI: Metric, DO: Domain, MO: Metric>(
    Box<dyn FnOnce(DI, MI) -> Fallible<Transformation<DI, MI, DO, MO>>>);
impl<DI: Domain, MI: Metric, DO: Domain, MO: Metric> PartialTransformation<DI, MI, DO, MO> {
    pub fn new(f: impl FnOnce(DI, MI) -> Fallible<Transformation<DI, MI, DO, MO>> + 'static) -> Self {
        Self(Box::new(f))
    }
    pub fn fix(self, input_domain: DI, input_metric: MI) -> Fallible<Transformation<DI, MI, DO, MO>> {
        (self.0)(input_domain, input_metric)
    }
}
pub struct PartialMeasurement<D: Domain, M: Metric, T: Carrier>(
    Box<dyn FnOnce(D, M) -> Fallible<Measurement<D, M, T>>>);
impl<D: Domain, M: Metric, T: Carrier> PartialMeasurement<D, M, T> {
    pub fn new(f: impl FnOnce(D, M) -> Fallible<Measurement<D, M, T>> + 'static) -> Self {
        Self(Box::new(f))
    }
    pub fn fix(self, input_domain: D, input_metric: M) -> Fallible<Measurement<D, M, T>> {
        (self.0)(input_domain, input_metric)
    }
}
pub fn then_count<TIA, TO>()
    -> PartialTransformation<VectorDomain<AtomDomain<TIA>>, SymmetricDistance, AtomDomain<TO>, AbsoluteDistance>
where
    TIA: Carrier + PartialOrd + Clone + std::fmt::Debug + 'static,
    TO: SignedCarrier,
    VectorDomain<AtomDomain<TIA>>: SupportedSpace<SymmetricDistance>,
{
    PartialTransformation::new(make_count)
}
pub fn then_gaussian<D: Domain + SupportedSpace<M> + 'static, M: Metric + 'static>(scale: f64)
    -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_gaussian(d, m, scale))
}
pub fn then_laplace<D: Domain + SupportedSpace<M> + 'static, M: Metric + 'static>(scale: f64)
    -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_laplace(d, m, scale))
}

pub fn make_chain_tt<DI: Domain, MI: Metric, DX: Domain, MX: Metric, DO: Domain, MO: Metric>(
    transformation1: &Transformation<DX, MX, DO, MO>,
    transformation0: &Transformation<DI, MI, DX, MX>,
) -> Fallible<Transformation<DI, MI, DO, MO>> {
    transformation0.then(transformation1)
}
pub fn make_chain_mt<DI: Domain, MI: Metric, DX: Domain, MX: Metric, TO: Carrier>(
    measurement1: &Measurement<DX, MX, TO>,
    transformation0: &Transformation<DI, MI, DX, MX>,
) -> Fallible<Measurement<DI, MI, TO>> {
    transformation0.then_measurement(measurement1)
}

pub mod core {
    pub use crate::{Domain, Metric, Transformation, Measurement, PartialTransformation, PartialMeasurement};
}
pub mod domains {
    pub use crate::{AtomDomain, VectorDomain, FloatArrayDomain};
}
pub mod metrics {
    pub use crate::{AbsoluteDistance, DirectionalDistance, LengthDistance, SymmetricDistance, L1Distance, L2Distance, DiscreteDistance};
}
pub mod transformations {
    pub use crate::{make_identity, make_count, make_clamp, make_bounded_sum, make_nonzero, then_count};
}
pub mod measurements {
    pub use crate::{make_laplace, make_gaussian, make_randomized_response_bool, then_laplace, then_gaussian};
}
pub mod combinators {
    pub use crate::{make_chain_tt, make_chain_mt};
}
pub mod error {
    pub use crate::{Error, Fallible};
}
