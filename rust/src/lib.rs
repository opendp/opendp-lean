//! Typed framework handles over the checked native Lean backend.
//! Handles remain thread-local at this boundary; native computations are immutable.

use std::{cell::{Cell, RefCell}, collections::BTreeMap, marker::PhantomData, ptr::NonNull, rc::Rc, sync::OnceLock};

#[allow(dead_code, non_camel_case_types)]
mod ffi { include!(concat!(env!("OUT_DIR"), "/bindings.rs")); }
use ffi::*;

pub use ffi::Error;
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for Error {}
pub type Fallible<T> = std::result::Result<T, Error>;
pub type Result<T> = Fallible<T>;

thread_local! { static NATIVE_DEPTH: Cell<usize> = const { Cell::new(0) }; }

fn native<T>(f: impl FnOnce() -> T) -> Result<T> {
    static INIT: OnceLock<bool> = OnceLock::new();
    if !*INIT.get_or_init(|| unsafe {
        let ok = odp_init() == 0;
        odp_thread_detach();
        ok
    }) { return Err(Error::FFI); }
    struct Attached;
    impl Drop for Attached {
        fn drop(&mut self) {
            NATIVE_DEPTH.with(|depth| {
                depth.set(depth.get() - 1);
                if depth.get() == 0 { unsafe { odp_thread_detach() } }
            });
        }
    }
    // A native release can invoke a Rust decoder, which itself calls the
    // interchange API. Keep the native thread attached until the outer call ends.
    NATIVE_DEPTH.with(|depth| {
        if depth.get() == 0 { unsafe { odp_thread_attach() } }
        depth.set(depth.get() + 1);
    });
    let _attached = Attached;
    Ok(f())
}

macro_rules! handle {
    ($name:ident, $raw:ident, $free:ident) => {
        #[doc(hidden)]
        pub struct $name(NonNull<$raw>);
        impl $name {
            fn new(p: *mut $raw) -> Result<Self> {
                NonNull::new(p).map(Self).ok_or(Error::FFI)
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
handle!(NativeDomain, odp_domain, odp_domain_free);
handle!(NativeTransformation, odp_dynamic, odp_dyn_free);
handle!(NativeMeasurement, odp_measurement, odp_measure_free);

fn status(f: impl FnOnce(*mut u64) -> i32) -> Result<u64> {
    let mut out = 0;
    let status = native(|| f(&mut out))?;
    if status == 0 { Ok(out) } else { Err(Error::from_status(status)) }
}
fn result<T>(f: impl FnOnce(*mut *mut T) -> i32) -> Result<*mut T> {
    let mut out = std::ptr::null_mut();
    let status = native(|| f(&mut out))?;
    if status == 0 { Ok(out) } else { Err(Error::from_status(status)) }
}
fn value(f: impl FnOnce() -> *mut odp_value) -> Result<Value> {
    Value::new(native(f)?)
}

mod sealed { pub trait Sealed {} }

/// Supported lossless fixed-width interchange types. Not user-extensible.
pub trait Carrier: sealed::Sealed + Sized + 'static {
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
/// Integers use exact native Nat or Int interchange; unsigned integers use Nat interchange.
pub trait IntegerCarrier: Carrier + Copy + Default + PartialOrd + std::fmt::Debug + 'static {
    #[doc(hidden)] const WIDTH: u8;
    #[doc(hidden)] const SIGNED: bool;
    #[doc(hidden)] fn word(self) -> u64;
}
impl IntegerCarrier for u64 {
    const WIDTH: u8 = 64;
    const SIGNED: bool = false;
    fn word(self) -> u64 { self }
}
macro_rules! signed_scalar {
    ($ty:ty, $width:expr) => {
        impl sealed::Sealed for $ty {}
        impl IntegerCarrier for $ty {
            const WIDTH: u8 = $width;
            const SIGNED: bool = true;
            fn word(self) -> u64 { self as i64 as u64 }
        }
        impl Carrier for $ty {
            fn pack(&self) -> Result<Value> {
                value(|| unsafe { odp_value_int64_bits(self.word()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                let word = status(|out| unsafe { odp_value_as_int64_bits(v.ptr(), out) })?;
                <$ty>::try_from(word as i64).map_err(|_| Error::Overflow)
            }
        }
    };
}
signed_scalar!(i8, 8);
signed_scalar!(i16, 16);
signed_scalar!(i32, 32);
signed_scalar!(i64, 64);
macro_rules! unsigned_scalar {
    ($ty:ty, $width:expr) => {
        impl sealed::Sealed for $ty {}
        impl IntegerCarrier for $ty {
            const WIDTH: u8 = $width;
            const SIGNED: bool = false;
            fn word(self) -> u64 { self as u64 }
        }
        impl Carrier for $ty {
            fn pack(&self) -> Result<Value> {
                value(|| unsafe { odp_value_nat(self.word()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                <$ty>::try_from(status(|out| unsafe { odp_value_as_nat(v.ptr(), out) })?).map_err(|_| Error::Overflow)
            }
        }
    };
}
unsigned_scalar!(u8, 8);
unsigned_scalar!(u16, 16);
unsigned_scalar!(u32, 32);
scalar!(bool, odp_value_bool, odp_value_as_bool, |x: bool| x as u8, |x: u64| x != 0);
scalar!(f64, odp_value_float_bits, odp_value_as_float_bits, f64::to_bits, f64::from_bits);
scalar!(f32, odp_value_float32_bits, odp_value_as_float32_bits, |x: f32| u64::from(x.to_bits()), |x: u64| f32::from_bits(x as u32));

macro_rules! vector {
    ($ty:ty, $word:ty, $pack:ident, $copy:ident, $len:ident) => {
        impl sealed::Sealed for Vec<$ty> {}
        impl Carrier for Vec<$ty> {
            fn pack(&self) -> Result<Value> {
                value(|| unsafe { $pack(self.as_ptr().cast::<$word>(), self.len()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                let n = usize::try_from(status(|out| unsafe { $len(v.ptr(), out) })?).map_err(|_| Error::FFI)?;
                let mut xs = vec![0 as $ty; n];
                let status = native(|| unsafe { $copy(v.ptr(), xs.as_mut_ptr().cast::<$word>(), n) })?;
                if status != 0 {
                    return Err(Error::from_status(status));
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
                words.into_iter().map(|x| <$ty>::try_from(x).map_err(|_| Error::Overflow)).collect()
            }
        }
    };
}
signed_vector!(i8);
signed_vector!(i16);
signed_vector!(i32);
macro_rules! unsigned_vector {
    ($ty:ty) => {
        impl sealed::Sealed for Vec<$ty> {}
        impl Carrier for Vec<$ty> {
            fn pack(&self) -> Result<Value> {
                let words: Vec<u64> = self.iter().map(|x| x.word()).collect();
                value(|| unsafe { odp_value_nat64_array(words.as_ptr(), words.len()) })
            }
            fn unpack(v: &Value) -> Result<Self> {
                Vec::<u64>::unpack(v)?.into_iter().map(|x| <$ty>::try_from(x).map_err(|_| Error::Overflow)).collect()
            }
        }
    };
}
unsigned_vector!(u8);
unsigned_vector!(u16);
unsigned_vector!(u32);
vector!(f64, f64, odp_value_array, odp_value_copy_array, odp_value_array_len);
impl sealed::Sealed for Vec<f32> {}
impl Carrier for Vec<f32> {
    fn pack(&self) -> Result<Value> {
        let words: Vec<u64> = self.iter().map(|x| u64::from(x.to_bits())).collect();
        value(|| unsafe { odp_value_f32_array(words.as_ptr(), words.len()) })
    }
    fn unpack(v: &Value) -> Result<Self> {
        let n = usize::try_from(status(|out| unsafe { odp_value_f32_array_len(v.ptr(), out) })?).map_err(|_| Error::FFI)?;
        let mut words = vec![0u64; n];
        let status = native(|| unsafe { odp_value_copy_f32_array(v.ptr(), words.as_mut_ptr(), n) })?;
        if status != 0 { return Err(Error::from_status(status)); }
        Ok(words.into_iter().map(|x| f32::from_bits(x as u32)).collect())
    }
}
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

impl<Q: Carrier> sealed::Sealed for (u64, Q, Q) {}
impl<Q: Carrier> Carrier for (u64, Q, Q) {
    fn pack(&self) -> Result<Value> {
        let n = self.0.pack()?;
        let a = self.1.pack()?;
        let b = self.2.pack()?;
        value(|| unsafe { odp_value_partition(n.ptr(), a.ptr(), b.ptr()) })
    }
    fn unpack(v: &Value) -> Result<Self> {
        let n = value(|| unsafe { odp_value_first(v.ptr()) })?;
        let rest = value(|| unsafe { odp_value_second(v.ptr()) })?;
        let (a, b) = <(Q, Q)>::unpack(&rest)?;
        Ok((u64::unpack(&n)?, a, b))
    }
}
impl<K: IntegerCarrier + Ord, V: Carrier + Default> sealed::Sealed for BTreeMap<K, V> {}
impl<K: IntegerCarrier + Ord, V: Carrier + Default> Carrier for BTreeMap<K, V> {
    fn pack(&self) -> Result<Value> {
        let exemplar = (K::default(), V::default()).pack()?;
        let mut map = value(|| unsafe { odp_value_map_empty(exemplar.ptr()) })?;
        for (k, v) in self.iter().rev() {
            let k = k.pack()?;
            let v = v.pack()?;
            let entry = value(|| unsafe { odp_value_pair(k.ptr(), v.ptr()) })?;
            map = value(|| unsafe { odp_value_map_cons(entry.ptr(), map.ptr()) })?;
        }
        Ok(map)
    }
    fn unpack(v: &Value) -> Result<Self> {
        let entries = value(|| unsafe { odp_value_map_to_list(v.ptr()) })?;
        let n = status(|out| unsafe { odp_value_list_len(entries.ptr(), out) })?;
        (0..n).map(|i| {
            let entry = value(|| unsafe { odp_value_list_get(entries.ptr(), i) })?;
            <(K, V)>::unpack(&entry)
        }).collect()
    }
}

/// The native metric-space descriptor determines the carrier.
pub trait Domain: sealed::Sealed + Clone + PartialEq + std::fmt::Debug + Sized {
    type Carrier: Carrier;
    fn member(&self, value: &Self::Carrier) -> Fallible<bool> {
        let d = self.native_domain()?;
        let v = value.pack()?;
        Ok(status(|out| unsafe { odp_domain_member(d.ptr(), v.ptr(), out) })? != 0)
    }
    #[doc(hidden)] fn read(s: &NativeSpace) -> Result<Self>;
    #[doc(hidden)] fn native_domain(&self) -> Result<NativeDomain>;
    #[doc(hidden)] fn into_native_space(self, metric: u8) -> Result<NativeSpace> {
        let d = self.native_domain()?;
        NativeSpace::new(native(|| unsafe { odp_space_new(d.ptr(), metric) })?)
    }
}
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct IntDomain<T> { pub lower: Option<T>, pub upper: Option<T> }
#[derive(Debug, Clone, PartialEq, Default)]
pub struct FloatDomain<T = f64> {
    pub lower: Option<T>,
    pub upper: Option<T>,
    pub nan: bool,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct BoolDomain;
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct VectorDomain<D: Domain> { pub element_domain: D, pub size: Option<usize> }
impl<D: Domain> VectorDomain<D> {
    pub fn new(element_domain: D) -> Self { Self { element_domain, size: None } }
    pub fn with_size(mut self, size: usize) -> Self { self.size = Some(size); self }
    pub fn without_size(mut self) -> Self { self.size = None; self }
}
impl<T: IntegerCarrier> IntDomain<T> {
    pub fn new_closed((lower, upper): (T, T)) -> Fallible<Self> {
        if !(lower <= upper) { return Err(Error::FFI); }
        Ok(Self { lower: Some(lower), upper: Some(upper) })
    }
}
impl<T: FloatingCarrier> FloatDomain<T> {
    pub fn new(bounds: Option<(T, T)>, nan: bool) -> Fallible<Self> {
        match bounds {
            Some((lo, hi)) if lo <= hi => Ok(Self { lower: Some(lo), upper: Some(hi), nan }),
            None => Ok(Self { lower: None, upper: None, nan }),
            _ => Err(Error::FFI),
        }
    }
}
pub type FloatArrayDomain = VectorDomain<FloatDomain<f64>>;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MapDomain<K: Domain, V: Domain> {
    pub key_domain: K,
    pub value_domain: V,
}
impl<K: Domain, V: Domain> MapDomain<K, V> {
    pub fn new(key_domain: K, value_domain: V) -> Self { Self { key_domain, value_domain } }
}

fn optional<T: Carrier>(f: impl FnOnce() -> *mut odp_value) -> Result<Option<T>> {
    let p = native(f)?;
    if p.is_null() { Ok(None) } else { Ok(Some(T::unpack(&Value::new(p)?)?)) }
}
fn bound_flags<T>(lower: &Option<T>, upper: &Option<T>) -> u8 {
    u8::from(lower.is_some()) + 2 * u8::from(upper.is_some())
}
fn scalar_int_domain<T: IntegerCarrier>(d: &IntDomain<T>) -> Result<NativeDomain> {
    let flags = bound_flags(&d.lower, &d.upper);
    let (lo, hi) = (d.lower.unwrap_or_default().word(), d.upper.unwrap_or_default().word());
    if !T::SIGNED {
        NativeDomain::new(native(|| unsafe { odp_domain_nat(T::WIDTH, flags, lo, hi) })?)
    } else {
        NativeDomain::new(native(|| unsafe { odp_domain_int(T::WIDTH, flags, lo, hi) })?)
    }
}
/// Native floating carriers select their own bit-preserving domain constructors.
pub trait FloatingCarrier: Carrier + Copy + Default + PartialOrd + std::fmt::Debug + 'static {
    #[doc(hidden)] fn word(self) -> u64;
    #[doc(hidden)] fn scalar_domain(flags: u8, nan: u8, lo: u64, hi: u64) -> Result<NativeDomain>;
}
macro_rules! float_carrier {
    ($ty:ty, $scalar:ident) => {
        impl FloatingCarrier for $ty {
            fn word(self) -> u64 { self.to_bits() as u64 }
            fn scalar_domain(flags: u8, nan: u8, lo: u64, hi: u64) -> Result<NativeDomain> {
                NativeDomain::new(native(|| unsafe { $scalar(flags, nan, lo, hi) })?)
            }
        }
    };
}
float_carrier!(f64, odp_domain_float);
float_carrier!(f32, odp_domain_float32);

fn native_bool_domain() -> Result<NativeDomain> {
    NativeDomain::new(native(|| unsafe { odp_domain_bool() })?)
}
impl<T: IntegerCarrier> sealed::Sealed for IntDomain<T> {}
impl<T: IntegerCarrier> Domain for IntDomain<T> {
    type Carrier = T;
    fn native_domain(&self) -> Result<NativeDomain> { scalar_int_domain(self) }
    fn read(s: &NativeSpace) -> Result<Self> {
        Ok(Self { lower: optional(|| unsafe { odp_space_lower(s.ptr()) })?,
                  upper: optional(|| unsafe { odp_space_upper(s.ptr()) })? })
    }
}
impl<T: FloatingCarrier> sealed::Sealed for FloatDomain<T> {}
impl<T: FloatingCarrier> Domain for FloatDomain<T> {
    type Carrier = T;
    fn native_domain(&self) -> Result<NativeDomain> {
        let flags = bound_flags(&self.lower, &self.upper);
        T::scalar_domain(flags, self.nan as u8, self.lower.unwrap_or_default().word(),
            self.upper.unwrap_or_default().word())
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        Ok(Self { lower: optional(|| unsafe { odp_space_lower(s.ptr()) })?,
                  upper: optional(|| unsafe { odp_space_upper(s.ptr()) })?,
                  nan: status(|out| unsafe { odp_space_nan(s.ptr(), out) })? != 0 })
    }
}
impl sealed::Sealed for BoolDomain {}
impl Domain for BoolDomain {
    type Carrier = bool;
    fn native_domain(&self) -> Result<NativeDomain> { native_bool_domain() }
    fn read(_: &NativeSpace) -> Result<Self> { Ok(Self) }
}
impl<D: Domain> sealed::Sealed for VectorDomain<D> {}
impl<D: Domain> Domain for VectorDomain<D> where Vec<D::Carrier>: Carrier {
    type Carrier = Vec<D::Carrier>;
    fn native_domain(&self) -> Result<NativeDomain> {
        let element = self.element_domain.native_domain()?;
        NativeDomain::new(native(|| unsafe {
            odp_domain_vector(element.ptr(), self.size.is_some() as u8, self.size.unwrap_or(0) as u64)
        })?)
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        let size: Option<u64> = optional(|| unsafe { odp_space_size(s.ptr()) })?;
        Ok(Self { element_domain: D::read(s)?,
            size: size.map(usize::try_from).transpose().map_err(|_| Error::FFI)? })
    }
}

impl<K: Domain, V: Domain> sealed::Sealed for MapDomain<K, V> {}
impl<K: IntegerCarrier + Ord, V: IntegerCarrier> Domain for MapDomain<IntDomain<K>, IntDomain<V>> {
    type Carrier = BTreeMap<K, V>;
    fn native_domain(&self) -> Result<NativeDomain> {
        let key = self.key_domain.native_domain()?;
        let val = self.value_domain.native_domain()?;
        NativeDomain::new(native(|| unsafe { odp_domain_map(key.ptr(), val.ptr()) })?)
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        fn read_atom<T: IntegerCarrier>(d: &NativeDomain) -> Result<IntDomain<T>> {
            Ok(IntDomain {
                lower: optional(|| unsafe { odp_domain_lower(d.ptr()) })?,
                upper: optional(|| unsafe { odp_domain_upper(d.ptr()) })?,
            })
        }
        let d = NativeDomain::new(native(|| unsafe { odp_space_domain(s.ptr()) })?)?;
        let key = NativeDomain::new(native(|| unsafe { odp_domain_map_key(d.ptr()) })?)?;
        let val = NativeDomain::new(native(|| unsafe { odp_domain_map_value(d.ptr()) })?)?;
        Ok(Self::new(read_atom(&key)?, read_atom(&val)?))
    }
}
impl<K: IntegerCarrier + Ord, V: FloatingCarrier> Domain for MapDomain<IntDomain<K>, FloatDomain<V>> {
    type Carrier = BTreeMap<K, V>;
    fn native_domain(&self) -> Result<NativeDomain> {
        let key = self.key_domain.native_domain()?;
        let val = self.value_domain.native_domain()?;
        NativeDomain::new(native(|| unsafe { odp_domain_map(key.ptr(), val.ptr()) })?)
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        fn read_atom<T: IntegerCarrier>(d: &NativeDomain) -> Result<IntDomain<T>> {
            Ok(IntDomain {
                lower: optional(|| unsafe { odp_domain_lower(d.ptr()) })?,
                upper: optional(|| unsafe { odp_domain_upper(d.ptr()) })?,
            })
        }
        let d = NativeDomain::new(native(|| unsafe { odp_space_domain(s.ptr()) })?)?;
        let key = NativeDomain::new(native(|| unsafe { odp_domain_map_key(d.ptr()) })?)?;
        let val = NativeDomain::new(native(|| unsafe { odp_domain_map_value(d.ptr()) })?)?;
        Ok(Self::new(read_atom(&key)?, FloatDomain {
            lower: optional(|| unsafe { odp_domain_lower(val.ptr()) })?,
            upper: optional(|| unsafe { odp_domain_upper(val.ptr()) })?,
            nan: status(|out| unsafe { odp_domain_nan(val.ptr(), out) })? != 0,
        }))
    }
}

pub trait Metric: sealed::Sealed + Default + Clone + PartialEq + std::fmt::Debug {
    type Distance: Carrier;
    #[doc(hidden)] const SELECTOR: u8;
    #[doc(hidden)] fn selector(&self) -> u8 { Self::SELECTOR }
    #[doc(hidden)] fn from_selector(selector: u64) -> Result<Self> {
        if selector == u64::from(Self::SELECTOR) { Ok(Self::default()) } else { Err(Error::MetricMismatch) }
    }
}
macro_rules! metric {
    ($name:ident, $distance:ty, $selector:expr) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
        pub struct $name;
        impl sealed::Sealed for $name {}
        impl Metric for $name {
            type Distance = $distance;
            const SELECTOR: u8 = $selector;
        }
    }
}
macro_rules! numeric_metric {
    ($name:ident, $selector:expr) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
        pub struct $name<Q = u64>(PhantomData<fn() -> Q>);
        impl<Q> sealed::Sealed for $name<Q> {}
        impl Metric for $name<u64> {
            type Distance = u64;
            const SELECTOR: u8 = $selector;
        }
    };
}
numeric_metric!(AbsoluteDistance, METRIC_ABSOLUTE);
impl Metric for AbsoluteDistance<f64> {
    type Distance = f64;
    const SELECTOR: u8 = METRIC_ABSOLUTE_FLOAT;
}
impl Metric for AbsoluteDistance<f32> {
    type Distance = f32;
    const SELECTOR: u8 = METRIC_ABSOLUTE_FLOAT32;
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct DirectionalDistance;
impl sealed::Sealed for DirectionalDistance {}
impl Metric for DirectionalDistance {
    type Distance = (u64, u64);
    const SELECTOR: u8 = METRIC_DIRECTIONAL;
}
metric!(LengthDistance, u64, METRIC_LENGTH);
metric!(SymmetricDistance, u64, METRIC_SYMMETRIC);
numeric_metric!(L1Distance, METRIC_L1);
impl Metric for L1Distance<f64> {
    type Distance = f64;
    const SELECTOR: u8 = METRIC_L1_FLOAT;
}
impl Metric for L1Distance<f32> {
    type Distance = f32;
    const SELECTOR: u8 = METRIC_L1_FLOAT32;
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct L2Distance<Q = f64>(PhantomData<fn() -> Q>);
impl<Q> sealed::Sealed for L2Distance<Q> {}
impl Metric for L2Distance<f64> {
    type Distance = f64;
    const SELECTOR: u8 = METRIC_L2;
}
impl Metric for L2Distance<f32> {
    type Distance = f32;
    const SELECTOR: u8 = METRIC_L2_FLOAT32;
}
impl Metric for L2Distance<u64> {
    type Distance = u64;
    const SELECTOR: u8 = METRIC_L2_NAT;
}
// Keep integer width in the metric selector, not the numerical kernel.
macro_rules! integer_metrics {
    ($ty:ty, $absolute:expr, $l1:expr, $l2:expr) => {
        impl Metric for AbsoluteDistance<$ty> {
            type Distance = $ty;
            const SELECTOR: u8 = $absolute;
        }
        impl Metric for L1Distance<$ty> {
            type Distance = $ty;
            const SELECTOR: u8 = $l1;
        }
        impl Metric for L2Distance<$ty> {
            type Distance = $ty;
            const SELECTOR: u8 = $l2;
        }
    };
}
integer_metrics!(i8, METRIC_ABSOLUTE_I8, METRIC_L1_I8, METRIC_L2_I8);
integer_metrics!(i16, METRIC_ABSOLUTE_I16, METRIC_L1_I16, METRIC_L2_I16);
integer_metrics!(i32, METRIC_ABSOLUTE_I32, METRIC_L1_I32, METRIC_L2_I32);
integer_metrics!(i64, METRIC_ABSOLUTE_I64, METRIC_L1_I64, METRIC_L2_I64);
integer_metrics!(u8, METRIC_ABSOLUTE_U8, METRIC_L1_U8, METRIC_L2_U8);
integer_metrics!(u16, METRIC_ABSOLUTE_U16, METRIC_L1_U16, METRIC_L2_U16);
integer_metrics!(u32, METRIC_ABSOLUTE_U32, METRIC_L1_U32, METRIC_L2_U32);
metric!(DiscreteDistance, bool, METRIC_DISCRETE);

#[derive(Debug, Clone, Copy, PartialEq, Default)]
pub struct LInfDistance<Q = u64> {
    pub monotonic: bool,
    dtype: PhantomData<fn() -> Q>,
}
impl<Q> LInfDistance<Q> {
    pub fn new(monotonic: bool) -> Self { Self { monotonic, dtype: PhantomData } }
}
impl<Q> sealed::Sealed for LInfDistance<Q> {}
macro_rules! linf_metric {
    ($distance:ty, $tag:ident, $mono:ident) => {
        impl Metric for LInfDistance<$distance> {
            type Distance = $distance;
            const SELECTOR: u8 = $tag;
            fn selector(&self) -> u8 { if self.monotonic { $mono } else { $tag } }
            fn from_selector(selector: u64) -> Result<Self> {
                match u8::try_from(selector).ok() {
                    Some($tag) => Ok(Self::new(false)),
                    Some($mono) => Ok(Self::new(true)),
                    _ => Err(Error::MetricMismatch),
                }
            }
        }
    };
}
linf_metric!(u64, METRIC_LINF, METRIC_LINF_MONOTONIC);
linf_metric!(f64, METRIC_LINF_FLOAT, METRIC_LINF_FLOAT_MONOTONIC);
linf_metric!(f32, METRIC_LINF_FLOAT32, METRIC_LINF_FLOAT32_MONOTONIC);
linf_metric!(i8, METRIC_LINF_I8, METRIC_LINF_I8_MONOTONIC);
linf_metric!(i16, METRIC_LINF_I16, METRIC_LINF_I16_MONOTONIC);
linf_metric!(i32, METRIC_LINF_I32, METRIC_LINF_I32_MONOTONIC);
linf_metric!(i64, METRIC_LINF_I64, METRIC_LINF_I64_MONOTONIC);
linf_metric!(u8, METRIC_LINF_U8, METRIC_LINF_U8_MONOTONIC);
linf_metric!(u16, METRIC_LINF_U16, METRIC_LINF_U16_MONOTONIC);
linf_metric!(u32, METRIC_LINF_U32, METRIC_LINF_U32_MONOTONIC);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct L01InfDistance<Q = u64>(PhantomData<fn() -> Q>);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct L02InfDistance<Q = f64>(PhantomData<fn() -> Q>);
impl<Q> sealed::Sealed for L01InfDistance<Q> {}
impl<Q> sealed::Sealed for L02InfDistance<Q> {}
macro_rules! partition_metrics {
    ($ty:ty, $l1:expr, $l2:expr) => {
        impl Metric for L01InfDistance<$ty> {
            type Distance = (u64, $ty, $ty);
            const SELECTOR: u8 = $l1;
        }
        impl Metric for L02InfDistance<$ty> {
            type Distance = (u64, $ty, $ty);
            const SELECTOR: u8 = $l2;
        }
    };
}
partition_metrics!(u64, METRIC_L01INF, METRIC_L02INF);
partition_metrics!(f64, METRIC_L01INF_FLOAT, METRIC_L02INF_FLOAT);
partition_metrics!(f32, METRIC_L01INF_FLOAT32, METRIC_L02INF_FLOAT32);
partition_metrics!(i8, METRIC_L01INF_I8, METRIC_L02INF_I8);
partition_metrics!(i16, METRIC_L01INF_I16, METRIC_L02INF_I16);
partition_metrics!(i32, METRIC_L01INF_I32, METRIC_L02INF_I32);
partition_metrics!(i64, METRIC_L01INF_I64, METRIC_L02INF_I64);
partition_metrics!(u8, METRIC_L01INF_U8, METRIC_L02INF_U8);
partition_metrics!(u16, METRIC_L01INF_U16, METRIC_L02INF_U16);
partition_metrics!(u32, METRIC_L01INF_U32, METRIC_L02INF_U32);

struct Space<D: Domain, M: Metric>(NativeSpace, PhantomData<(D, M)>);
impl<D: Domain, M: Metric> Space<D, M> {
    fn from_raw(p: *mut odp_space) -> Result<Self> { Ok(Self(NativeSpace::new(p)?, PhantomData)) }
    pub fn new(domain: D, metric: M) -> Result<Self> {
        Ok(Self(domain.into_native_space(metric.selector())?, PhantomData))
    }
    pub fn domain(&self) -> Result<D> { D::read(&self.0) }
    pub fn metric(&self) -> Result<M> {
        M::from_selector(status(|out| unsafe { odp_space_metric_tag(self.0.ptr(), out) })?)
    }
}

/// Type parameters describe the actual native input/output metric spaces.
pub struct Transformation<DI: Domain, MI: Metric, DO: Domain, MO: Metric>(
    NativeTransformation, PhantomData<(DI, MI, DO, MO)>);
impl<DI: Domain, MI: Metric, DO: Domain, MO: Metric> Transformation<DI, MI, DO, MO> {
    fn from_raw(p: *mut odp_dynamic) -> Result<Self> { Ok(Self(NativeTransformation::new(p)?, PhantomData)) }
    pub fn input_space(&self) -> Fallible<(DI, MI)> {
        let s = Space::<DI, MI>::from_raw(native(|| unsafe { odp_dyn_input_space(self.0.ptr()) })?)?;
        Ok((s.domain()?, s.metric()?))
    }
    pub fn output_space(&self) -> Fallible<(DO, MO)> {
        let s = Space::<DO, MO>::from_raw(native(|| unsafe { odp_dyn_output_space(self.0.ptr()) })?)?;
        Ok((s.domain()?, s.metric()?))
    }
    pub fn check(&self, d_in: &MI::Distance, d_out: &MO::Distance) -> Fallible<bool> {
        let d_in = d_in.pack()?;
        let d_out = d_out.pack()?;
        Ok(status(|out| unsafe {
            odp_dyn_check(self.0.ptr(), d_in.ptr(), d_out.ptr(), out)
        })? != 0)
    }
    pub fn invoke(&self, arg: &DI::Carrier) -> Result<DO::Carrier> {
        let arg = arg.pack()?;
        DO::Carrier::unpack(&Value::new(result(|out| unsafe { odp_dyn_invoke(self.0.ptr(), arg.ptr(), out) })?)?)
    }
    pub fn map(&self, d: &MI::Distance) -> Result<MO::Distance> {
        let d = d.pack()?;
        MO::Distance::unpack(&Value::new(result(|out| unsafe { odp_dyn_map(self.0.ptr(), d.ptr(), out) })?)?)
    }
    pub fn then<D: Domain, M: Metric>(&self, next: &Transformation<DO, MO, D, M>)
        -> Result<Transformation<DI, MI, D, M>> {
        Transformation::from_raw(result(|out| unsafe { odp_dyn_chain(self.0.ptr(), next.0.ptr(), out) })?)
    }
    pub fn then_measurement<T: 'static>(&self, next: &Measurement<DO, MO, T>)
        -> Result<Measurement<DI, MI, T>> {
        Measurement::from_parts(
            result(|out| unsafe { odp_then_measurement(self.0.ptr(), next.0.ptr(), out) })?,
            next.1.clone())
    }
}

// A decoder consumes only the native private release. Arbitrary public
// postprocessing need not introduce a new native carrier or callback.
type ReleaseDecoder<T> = Rc<dyn Fn(&Value) -> Result<T>>;
pub struct Measurement<D: Domain, M: Metric, T>(
    NativeMeasurement, ReleaseDecoder<T>, PhantomData<(D, M)>);
impl<D: Domain, M: Metric, T: Carrier> Measurement<D, M, T> {
    fn from_raw(p: *mut odp_measurement) -> Result<Self> {
        Self::from_parts(p, Rc::new(T::unpack))
    }
}
impl<D: Domain, M: Metric, T: 'static> Measurement<D, M, T> {
    fn from_parts(p: *mut odp_measurement, decode: ReleaseDecoder<T>) -> Result<Self> {
        Ok(Self(NativeMeasurement::new(p)?, decode, PhantomData))
    }
    pub fn input_space(&self) -> Fallible<(D, M)> {
        let s = Space::<D, M>::from_raw(native(|| unsafe { odp_measure_input_space(self.0.ptr()) })?)?;
        Ok((s.domain()?, s.metric()?))
    }
    pub fn invoke(&self, arg: &D::Carrier) -> Result<T> {
        let arg = arg.pack()?;
        (self.1)(&Value::new(result(|out| unsafe { odp_measure_invoke(self.0.ptr(), arg.ptr(), out) })?)?)
    }
    pub fn map(&self, d: &M::Distance) -> Result<PrivacyGuarantee> {
        let d = d.pack()?;
        Ok(PrivacyGuarantee(Value::new(result(|out| unsafe { odp_measure_map(self.0.ptr(), d.ptr(), out) })?)?))
    }
    pub fn check(&self, d_in: &M::Distance, epsilon: f64, delta: (u64, u64)) -> Fallible<bool> {
        self.map(d_in)?.allows(epsilon, delta)
    }
    /// The function must use only the private release and public state.
    pub fn postprocess<U: 'static>(&self, function: impl Fn(T) -> U + 'static)
        -> Result<Measurement<D, M, U>> {
        let decode = self.1.clone();
        Measurement::from_parts(native(|| unsafe { odp_measure_retain(self.0.ptr()) })?,
            Rc::new(move |v| Ok(function(decode(v)?))))
    }
    pub fn pair<U: 'static>(&self, other: &Measurement<D, M, U>)
        -> Result<Measurement<D, M, (T, U)>> {
        let (left, right) = (self.1.clone(), other.1.clone());
        Measurement::from_parts(
            result(|out| unsafe { odp_measure_pair(self.0.ptr(), other.0.ptr(), out) })?,
            Rc::new(move |v| {
                let a = value(|| unsafe { odp_value_first(v.ptr()) })?;
                let b = value(|| unsafe { odp_value_second(v.ptr()) })?;
                Ok((left(&a)?, right(&b)?))
            }))
    }
}
/// A fixed bound, using the same variants as OpenDP's MultiDP API.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum PrivacyBudget {
    ApproxDP(f64, f64),
    ZCDP(f64, f64),
    RenyiDP(f64, f64, f64),
}

impl PrivacyBudget {
    pub fn allows(&self, guarantee: &PrivacyGuarantee) -> Result<bool> {
        let g = guarantee.0.ptr();
        let value = match *self {
            Self::ApproxDP(e, d) =>
                status(|out| unsafe { odp_guarantee_allows_f64(g, e.to_bits(), d.to_bits(), out) })?,
            Self::ZCDP(r, d) =>
                status(|out| unsafe { odp_guarantee_allows_approx_zcdp(g, r.to_bits(), d.to_bits(), out) })?,
            Self::RenyiDP(a, e, d) =>
                status(|out| unsafe { odp_guarantee_allows_renyi(g, a.to_bits(), e.to_bits(), d.to_bits(), out) })?,
        };
        Ok(value != 0)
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

pub fn make_identity<D: Domain, M: Metric>(input_domain: D, input_metric: M)
    -> Fallible<Transformation<D, M, D, M>> {
    let space = Space::new(input_domain, input_metric)?;
    Transformation::from_raw(native(|| unsafe { odp_space_identity(space.0.ptr()) })?)
}
pub fn make_laplace<D: Domain, M: Metric>(input_domain: D, input_metric: M, scale: f64)
    -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe { odp_make_laplace(space.0.ptr(), scale.to_bits()) })?)
}
pub fn make_k_norm_staircase<D: Domain, M: Metric>(
    input_domain: D, input_metric: M, epsilon: f64, delta: f64, r: f64,
) -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe {
        odp_make_k_norm_staircase(space.0.ptr(), epsilon.to_bits(), delta.to_bits(), r.to_bits())
    })?)
}
pub fn then_k_norm_staircase<D: Domain + 'static, M: Metric + 'static>(
    epsilon: f64, delta: f64, r: f64,
) -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_k_norm_staircase(d, m, epsilon, delta, r))
}
pub fn make_laplace_threshold<D: Domain, M: Metric, T: Carrier + Copy>(
    input_domain: D, input_metric: M, scale: f64, threshold: T,
) -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    let t = threshold.pack()?;
    Measurement::from_raw(native(|| unsafe {
        odp_make_laplace_threshold(space.0.ptr(), scale.to_bits(), t.ptr())
    })?)
}
pub fn then_laplace_threshold<D: Domain + 'static, M: Metric + 'static, T: Carrier + Copy>(
    scale: f64, threshold: T,
) -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_laplace_threshold(d, m, scale, threshold))
}
pub fn make_gaussian_threshold<D: Domain, M: Metric, T: Carrier + Copy>(
    input_domain: D, input_metric: M, scale: f64, threshold: T,
) -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    let t = threshold.pack()?;
    Measurement::from_raw(native(|| unsafe {
        odp_make_gaussian_threshold(space.0.ptr(), scale.to_bits(), t.ptr())
    })?)
}
pub fn then_gaussian_threshold<D: Domain + 'static, M: Metric + 'static, T: Carrier + Copy>(
    scale: f64, threshold: T,
) -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_gaussian_threshold(d, m, scale, threshold))
}
pub fn make_gaussian<D: Domain, M: Metric>(input_domain: D, input_metric: M, scale: f64)
    -> Fallible<Measurement<D, M, D::Carrier>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe { odp_make_gaussian(space.0.ptr(), scale.to_bits()) })?)
}
pub fn make_randomized_response_bool(prob: f64)
    -> Fallible<Measurement<BoolDomain, DiscreteDistance, bool>> {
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
pub struct PartialMeasurement<D: Domain, M: Metric, T>(
    Box<dyn FnOnce(D, M) -> Fallible<Measurement<D, M, T>>>);
impl<D: Domain, M: Metric, T: 'static> PartialMeasurement<D, M, T> {
    pub fn new(f: impl FnOnce(D, M) -> Fallible<Measurement<D, M, T>> + 'static) -> Self {
        Self(Box::new(f))
    }
    pub fn fix(self, input_domain: D, input_metric: M) -> Fallible<Measurement<D, M, T>> {
        (self.0)(input_domain, input_metric)
    }
}
pub fn then_identity<D: Domain + 'static, M: Metric + 'static>()
    -> PartialTransformation<D, M, D, M> {
    PartialTransformation::new(make_identity)
}
pub fn then_gaussian<D: Domain + 'static, M: Metric + 'static>(scale: f64)
    -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_gaussian(d, m, scale))
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum SelectionAlgorithm {
    Exponential = 0,
    PermuteAndFlip = 1,
}

pub fn make_noisy_max<D: Domain, M: Metric>(
    input_domain: D, input_metric: M, scale: f64, negate: bool, algorithm: SelectionAlgorithm,
) -> Fallible<Measurement<D, M, u64>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe {
        odp_make_noisy_max(space.0.ptr(), scale.to_bits(), u8::from(negate), algorithm as u8)
    })?)
}

pub fn then_noisy_max<D: Domain + 'static, M: Metric + 'static>(
    scale: f64, negate: bool, algorithm: SelectionAlgorithm,
) -> PartialMeasurement<D, M, u64> {
    PartialMeasurement::new(move |d, m| make_noisy_max(d, m, scale, negate, algorithm))
}

pub fn make_noisy_top_k<D: Domain, M: Metric>(
    input_domain: D, input_metric: M, scale: f64, k: u64, negate: bool, algorithm: SelectionAlgorithm,
) -> Fallible<Measurement<D, M, Vec<u64>>> {
    let space = Space::new(input_domain, input_metric)?;
    Measurement::from_raw(native(|| unsafe {
        odp_make_noisy_top_k(space.0.ptr(), scale.to_bits(), k, u8::from(negate), algorithm as u8)
    })?)
}

pub fn then_noisy_top_k<D: Domain + 'static, M: Metric + 'static>(
    scale: f64, k: u64, negate: bool, algorithm: SelectionAlgorithm,
) -> PartialMeasurement<D, M, Vec<u64>> {
    PartialMeasurement::new(move |d, m| make_noisy_top_k(d, m, scale, k, negate, algorithm))
}

pub fn then_laplace<D: Domain + 'static, M: Metric + 'static>(scale: f64)
    -> PartialMeasurement<D, M, D::Carrier> {
    PartialMeasurement::new(move |d, m| make_laplace(d, m, scale))
}

pub fn make_chain_tt<DI: Domain, MI: Metric, DX: Domain, MX: Metric, DO: Domain, MO: Metric>(
    transformation1: &Transformation<DX, MX, DO, MO>,
    transformation0: &Transformation<DI, MI, DX, MX>,
) -> Fallible<Transformation<DI, MI, DO, MO>> {
    transformation0.then(transformation1)
}
pub fn make_chain_mt<DI: Domain, MI: Metric, DX: Domain, MX: Metric, TO: 'static>(
    measurement1: &Measurement<DX, MX, TO>,
    transformation0: &Transformation<DI, MI, DX, MX>,
) -> Fallible<Measurement<DI, MI, TO>> {
    transformation0.then_measurement(measurement1)
}

pub fn make_chain_pm<D: Domain, M: Metric, T: 'static, U: 'static>(
    function: impl Fn(T) -> U + 'static, measurement: &Measurement<D, M, T>,
) -> Fallible<Measurement<D, M, U>> {
    measurement.postprocess(function)
}

pub mod core {
    pub use crate::{Domain, Metric, Transformation, Measurement, PartialTransformation, PartialMeasurement, Queryable, Odometer, OdometerQueryable};
}
pub mod measures {
    pub use crate::{PrivacyBudget, PrivacyGuarantee, RealizedPrivacyLoss};
}
pub mod domains {
    pub use crate::{IntDomain, FloatDomain, BoolDomain, VectorDomain, FloatArrayDomain, MapDomain};
}
pub mod metrics {
    pub use crate::{AbsoluteDistance, DirectionalDistance, LengthDistance, SymmetricDistance, L1Distance, L2Distance, LInfDistance, DiscreteDistance, L01InfDistance, L02InfDistance};
}
pub mod transformations {
    pub use crate::{make_identity, then_identity};
}
pub mod measurements {
    pub use crate::{make_k_norm_staircase, then_k_norm_staircase, make_laplace, make_gaussian, make_randomized_response_bool, then_laplace, then_gaussian, make_noisy_max, then_noisy_max, make_noisy_top_k, then_noisy_top_k, SelectionAlgorithm, make_laplace_threshold, then_laplace_threshold, make_gaussian_threshold, then_gaussian_threshold};
}
pub mod combinators {
    pub use crate::{make_chain_tt, make_chain_mt, make_chain_pm, make_composition, make_adaptive_composition, make_fully_adaptive_composition, make_privacy_filter, make_poisson, make_select_private_candidate_best, make_select_private_candidate_at_least, Repetitions};
}
pub mod error {
    pub use crate::{Error, Fallible};
}


/// Sample independently by record before evaluating a one-shot measurement.
/// The exact binary64 sampling probability and required certificates are
/// checked at the native boundary.
pub fn make_poisson<D: Domain, T: 'static>(
    measurement: &Measurement<VectorDomain<D>, SymmetricDistance, T>,
    sampling_probability: f64,
) -> Result<Measurement<VectorDomain<D>, SymmetricDistance, T>>
where Vec<D::Carrier>: Carrier {
    Measurement::from_parts(
        result(|out| unsafe {
            odp_make_poisson(measurement.0.ptr(), sampling_probability.to_bits(), out)
        })?,
        measurement.1.clone(),
    )
}

/// Public repetition law. Negative binomial with eta=1 is geometric.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Repetitions {
    NegativeBinomial { eta: f64 },
    Poisson,
}

impl Default for Repetitions {
    fn default() -> Self { Self::Geometric }
}

impl Repetitions {
    #[allow(non_upper_case_globals)]
    pub const Geometric: Self = Self::NegativeBinomial { eta: 1.0 };
    #[allow(non_upper_case_globals)]
    pub const Logarithmic: Self = Self::NegativeBinomial { eta: 0.0 };

    fn native_parameters(self) -> (u8, u64) {
        match self {
            Self::NegativeBinomial { eta } => (0, eta.to_bits()),
            Self::Poisson => (1, 0),
        }
    }
}

// The native handles and their foreign contexts are thread-local in Rust.
// C retains a context when it creates a closure and releases it on drop.
unsafe extern "C" fn retain_context<T>(p: *mut std::ffi::c_void) {
    Rc::increment_strong_count(p.cast::<T>());
}
unsafe extern "C" fn release_context<T>(p: *mut std::ffi::c_void) {
    let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        Rc::decrement_strong_count(p.cast::<T>());
    }));
}

fn callback<T>(context: &Rc<T>,
    invoke: unsafe extern "C" fn(*mut std::ffi::c_void, *const odp_value) -> *mut odp_value,
) -> odp_callback {
    odp_callback {
        context: Rc::as_ptr(context).cast_mut().cast(),
        invoke: Some(invoke),
        retain: Some(retain_context::<T>),
        release: Some(release_context::<T>),
    }
}

// The host token owns the candidate without serializing it or requiring Clone.
type Candidate<T> = RefCell<Option<T>>;
unsafe extern "C" fn unused_host_callback(_: *mut std::ffi::c_void, _: *const odp_value)
    -> *mut odp_value {
    std::ptr::null_mut()
}

unsafe extern "C" fn materialize_candidate<T: 'static>(
    context: *mut std::ffi::c_void, raw: *const odp_value,
) -> *mut odp_value {
    let out = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| -> Result<Value> {
        let decode = &*context.cast::<ReleaseDecoder<(f64, T)>>();
        // C owns this input for the entire callback.
        let input = std::mem::ManuallyDrop::new(Value::new(raw.cast_mut())?);
        let (score, candidate) = decode(&input)?;
        let owner = Rc::new(RefCell::new(Some(candidate)));
        let host = value(|| odp_value_host(&callback(&owner, unused_host_callback)))?;
        let score = score.pack()?;
        value(|| odp_value_pair(score.ptr(), host.ptr()))
    }));
    match out {
        Ok(Ok(v)) => {
            let raw = v.0.as_ptr();
            std::mem::forget(v); // transfer ownership to Lean
            raw
        }
        _ => std::ptr::null_mut(),
    }
}

fn select_private_candidate<D: Domain, M: Metric, T: 'static>(
    measurement: &Measurement<D, M, (f64, T)>, mean: f64,
    threshold: Option<f64>, repetitions: Repetitions,
) -> Result<Measurement<D, M, Option<(f64, T)>>> {
    let decode = Rc::new(measurement.1.clone());
    let materialized = NativeMeasurement::new(result(|out| unsafe {
        odp_measure_postprocess(measurement.0.ptr(),
            &callback(&decode, materialize_candidate::<T>), out)
    })?)?;
    let (dist, eta) = repetitions.native_parameters();
    let selected = result(|out| unsafe {
        match threshold {
            None => odp_make_select_private_candidate_best(materialized.ptr(), mean.to_bits(), eta, dist, out),
            Some(t) => odp_make_select_private_candidate_at_least(
                materialized.ptr(), mean.to_bits(), t.to_bits(), eta, dist, out),
        }
    })?;
    Measurement::from_parts(selected, Rc::new(|v| {
        let raw = native(|| unsafe { odp_value_option_get(v.ptr()) })?;
        if raw.is_null() { return Ok(None); }
        let pair = Value::new(raw)?;
        let score = value(|| unsafe { odp_value_first(pair.ptr()) })?;
        let host = value(|| unsafe { odp_value_second(pair.ptr()) })?;
        let token = status(|out| unsafe { odp_value_host_token(host.ptr(), out) })?;
        // Only materialize_candidate<T> creates the host values in this
        // measurement. The live host handle retains the context until we
        // finish moving out the selected candidate.
        let owner = unsafe { &*(token as usize as *const Candidate<T>) };
        let score = f64::unpack(&score)?;
        let candidate = owner.borrow_mut().take().ok_or(Error::FFI)?;
        Ok(Some((score, candidate)))
    }))
}

/// Select the highest score, retaining the latest tied candidate.
/// The count and discarded releases are not returned. Timing and failures
/// are outside the privacy guarantee.
pub fn make_select_private_candidate_best<D: Domain, M: Metric, T: 'static>(
    measurement: &Measurement<D, M, (f64, T)>, mean_repetitions: f64,
    repetitions: Repetitions,
) -> Result<Measurement<D, M, Option<(f64, T)>>> {
    select_private_candidate(measurement, mean_repetitions, None, repetitions)
}

/// Return the first passing release, with no further child invocations.
pub fn make_select_private_candidate_at_least<D: Domain, M: Metric, T: 'static>(
    measurement: &Measurement<D, M, (f64, T)>, mean_repetitions: f64,
    min_score: f64, repetitions: Repetitions,
) -> Result<Measurement<D, M, Option<(f64, T)>>> {
    select_private_candidate(measurement, mean_repetitions, Some(min_score), repetitions)
}

/// Independent composition of measurements with a common typed release.
/// The native constructor checks the actual input space descriptors.
pub fn make_composition<D: Domain, M: Metric, T: 'static>(
    measurements: &[Measurement<D, M, T>],
) -> Result<Measurement<D, M, Vec<T>>> {
    let handles: Vec<_> = measurements.iter().map(|m| m.0.ptr()).collect();
    let decoders: Vec<_> = measurements.iter().map(|m| m.1.clone()).collect();
    Measurement::from_parts(
        result(|out| unsafe { odp_measure_compose(handles.as_ptr(), handles.len(), out) })?,
        Rc::new(move |v| {
            decoders.iter().enumerate().map(|(i, decode)| {
                let item = value(|| unsafe { odp_value_list_get(v.ptr(), i as u64) })?;
                decode(&item)
            }).collect()
        }),
    )
}

/// A stateful release of an interactive measurement. The native state owns
/// the privacy accounting; Rust only decodes the child measurement's output.
pub struct Queryable<D: Domain, M: Metric>(Value, PhantomData<(D, M)>);
impl<D: Domain, M: Metric> Queryable<D, M> {
    fn unpack(v: &Value) -> Result<Self> {
        Ok(Self(value(|| unsafe { odp_value_retain(v.ptr()) })?, PhantomData))
    }

    pub fn eval<T: 'static>(&self, measurement: &Measurement<D, M, T>) -> Result<T> {
        let release = Value::new(result(|out| unsafe {
            odp_queryable_eval(self.0.ptr(), measurement.0.ptr(), out)
        })?)?;
        (measurement.1)(&release)
    }
}

/// Fixed per-query privacy allocations. Supports homogeneous pure DP,
/// approximate zCDP, or approximate RDP at a common order, with one-shot children.
pub fn make_adaptive_composition<D: Domain + 'static, M: Metric + 'static>(
    input_domain: D, input_metric: M, d_in: M::Distance, d_mids: Vec<PrivacyBudget>,
) -> Result<Measurement<D, M, Queryable<D, M>>> {
    use PrivacyBudget::*;
    let first = d_mids.first().copied().unwrap_or(ApproxDP(0., 0.));
    let (costs, slacks): (Vec<f64>, Vec<f64>) = d_mids.into_iter()
        .map(|budget| match (first, budget) {
            (ApproxDP(..), ApproxDP(e, delta)) => Ok((e, delta)),
            (ZCDP(..), ZCDP(e, delta)) => Ok((e, delta)),
            (RenyiDP(a, ..), RenyiDP(b, e, delta)) if a == b => Ok((e, delta)),
            _ => Err(Error::InvalidDistance),
        }).collect::<Result<Vec<_>>>()?.into_iter().unzip();
    let space = Space::new(input_domain, input_metric)?;
    let d = d_in.pack()?;
    let budgets = costs.pack()?;
    let deltas = slacks.pack()?;
    let ptr = match first {
        RenyiDP(order, ..) => result(|out| unsafe {
            odp_make_adaptive_renyi(space.0.ptr(), d.ptr(), budgets.ptr(), deltas.ptr(), order.to_bits(), out)
        })?,
        _ => result(|out| unsafe {
            odp_make_adaptive_composition(space.0.ptr(), d.ptr(), budgets.ptr(),
                deltas.ptr(), u8::from(matches!(first, ZCDP(..))), out)
        })?,
    };
    Measurement::from_parts(ptr, Rc::new(Queryable::unpack))
}

/// An uncapped adaptive compositor; unlike a measurement it does not
/// assert a fixed privacy guarantee.
pub struct Odometer<D: Domain, M: Metric>(Value, PhantomData<(D, M)>);

pub struct OdometerQueryable<D: Domain, M: Metric>(Queryable<D, M>);

impl<D: Domain, M: Metric> Odometer<D, M> {
    pub fn invoke(&self, data: &D::Carrier) -> Result<OdometerQueryable<D, M>> {
        let data = data.pack()?;
        let q = Value::new(result(|out| unsafe {
            odp_odometer_invoke(self.0.ptr(), data.ptr(), out)
        })?)?;
        Ok(OdometerQueryable(Queryable(q, PhantomData)))
    }
}

/// Realized accounting parameters, not a guarantee on a transcript distribution.
pub struct RealizedPrivacyLoss(Value);

impl RealizedPrivacyLoss {
    fn cost(&self, kind: u8, order: f64) -> Result<f64> {
        Ok(f64::from_bits(status(|out| unsafe {
            odp_realized_loss_cost(self.0.ptr(), kind, order.to_bits(), out)
        })?))
    }

    /// Realized pure-DP cost, rounded upward; infinity if unavailable.
    pub fn pure_dp(&self) -> Result<f64> { self.cost(0, 0.) }

    /// Realized (epsilon, delta), rounded upward; infinities if unavailable.
    pub fn approx_dp(&self) -> Result<(f64, f64)> { Ok((self.cost(3, 0.)?, self.cost(4, 0.)?)) }

    /// Realized zCDP cost, rounded upward; infinity if unavailable.
    pub fn zcdp(&self) -> Result<f64> { self.cost(1, 0.) }

    /// Realized (rho, delta), rounded upward; infinities if unavailable.
    pub fn approx_zcdp(&self) -> Result<(f64, f64)> { Ok((self.cost(5, 0.)?, self.cost(6, 0.)?)) }

    /// Realized zero-slack RDP cost at one order, infinity if unavailable.
    pub fn renyi_dp(&self, order: f64) -> Result<f64> { self.cost(2, order) }

    /// Realized (epsilon, delta) at one order, bounding both directions.
    pub fn approx_renyi_dp(&self, order: f64) -> Result<(f64, f64)> {
        Ok((self.cost(7, order)?, self.cost(8, 0.)?))
    }

    /// Compare only accounting parameters. Orders for compensated moments must
    /// be selected independently of the private transcript.
    pub fn fits(&self, budget: PrivacyBudget) -> Result<bool> {
        let (kind, order, bound, delta) = match budget {
            PrivacyBudget::ApproxDP(e, d) => (0, 0., e, d),
            PrivacyBudget::ZCDP(r, d) => (1, 0., r, d),
            PrivacyBudget::RenyiDP(a, e, d) => (2, a, e, d),
        };
        Ok(status(|out| unsafe {
            odp_realized_loss_fits(self.0.ptr(), kind, order.to_bits(), bound.to_bits(), delta.to_bits(), out)
        })? != 0)
    }
}

impl<D: Domain, M: Metric> OdometerQueryable<D, M> {
    pub fn eval<T: 'static>(&self, measurement: &Measurement<D, M, T>) -> Result<T> {
        self.0.eval(measurement)
    }

    /// Realized accumulated privacy parameters, not a fixed
    /// guarantee over the entire transcript law. The distance used in a
    /// privacy-loss argument must be fixed independently of the transcript.
    pub fn privacy_loss(&self, d_in: &M::Distance) -> Result<RealizedPrivacyLoss> {
        let d = d_in.pack()?;
        Ok(RealizedPrivacyLoss(Value::new(result(|out| unsafe {
            odp_odometer_privacy_loss(self.0.0.ptr(), d.ptr(), out)
        })?)?))
    }
}

/// Fully adaptive composition, with an optional maximum accounting radius.
pub fn make_fully_adaptive_composition<D: Domain, M: Metric>(
    input_domain: D, input_metric: M, d_in: Option<M::Distance>,
) -> Result<Odometer<D, M>> {
    let space = Space::new(input_domain, input_metric)?;
    let v = match d_in {
        None => value(|| unsafe { odp_make_odometer(space.0.ptr()) })?,
        Some(d) => {
            let d = d.pack()?;
            Value::new(result(|out| unsafe {
                odp_make_odometer_at(space.0.ptr(), d.ptr(), out)
            })?)?
        }
    };
    Ok(Odometer(v, PhantomData))
}

/// Constrain an odometer with a fixed total privacy budget.
pub fn make_privacy_filter<D: Domain + 'static, M: Metric + 'static>(
    odometer: Odometer<D, M>, d_in: M::Distance, d_out: PrivacyBudget,
) -> Result<Measurement<D, M, OdometerQueryable<D, M>>> {
    use PrivacyBudget::*;
    let d = d_in.pack()?;
    let ptr = match d_out {
        ApproxDP(e, delta) | ZCDP(e, delta) => result(|out| unsafe {
            odp_make_scalar_privacy_filter(odometer.0.ptr(), d.ptr(), e.to_bits(),
                delta.to_bits(), u8::from(matches!(d_out, ZCDP(..))), out)
        })?,
        RenyiDP(order, e, delta) => {
            let grid = vec![order].pack()?;
            let cap = vec![e].pack()?;
            result(|out| unsafe {
                odp_make_exact_rdp_filter(odometer.0.ptr(), d.ptr(), grid.ptr(), cap.ptr(), delta.to_bits(), out)
            })?
        }
    };
    Measurement::from_parts(ptr, Rc::new(|v| Ok(OdometerQueryable(Queryable::unpack(v)?))))
}
