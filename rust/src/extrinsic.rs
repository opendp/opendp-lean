//! Trusted host callbacks, using the same native ownership as Python and R.
//! Safe Rust handles and their captured values remain on the calling thread.

use super::*;
use std::{any::Any, cell::RefCell, ffi::c_void, panic::{catch_unwind, AssertUnwindSafe}};

const RUST_RUNTIME: u8 = 3;

unsafe extern "C" fn retain<T>(p: *mut c_void) {
    Rc::increment_strong_count(p.cast::<T>());
}
unsafe extern "C" fn release<T>(p: *mut c_void) {
    // A foreign destructor must never unwind through the Lean runtime.
    let _ = catch_unwind(AssertUnwindSafe(|| Rc::decrement_strong_count(p.cast::<T>())));
}
unsafe extern "C" fn invoke<F: Fn(&Value) -> Result<Value>>(
    p: *mut c_void, input: *const odp_value,
) -> *mut odp_value {
    catch_unwind(AssertUnwindSafe(|| -> Result<_> {
        let f = &*p.cast::<F>();
        let input = Value::new(odp_value_retain(input))?;
        let result = f(&input)?;
        Ok(odp_value_retain(result.ptr()))
    })).ok().and_then(Result::ok).unwrap_or(std::ptr::null_mut())
}
fn with_reference<T, R>(
    owner: Rc<T>,
    invoke: Option<unsafe extern "C" fn(*mut c_void, *const odp_value) -> *mut odp_value>,
    f: impl FnOnce(&odp_callback) -> R,
) -> R {
    // The local Rc owns the context until the ABI either retains it or fails.
    let reference = odp_callback {
        context: Rc::as_ptr(&owner).cast_mut().cast(),
        invoke, retain: Some(retain::<T>), release: Some(release::<T>),
    };
    f(&reference)
}
fn with_callback<F: Fn(&Value) -> Result<Value> + 'static, R>(
    function: F, f: impl FnOnce(&odp_callback) -> R,
) -> R {
    with_reference(Rc::new(function), Some(invoke::<F>), f)
}

/// An arbitrary thread-local Rust value. Native code owns a reference but
/// does not interpret it. The caller is responsible for any mutable state.
#[derive(Clone)]
pub struct ExtrinsicObject(Rc<dyn Any>);
impl ExtrinsicObject {
    pub fn new<T: 'static>(value: T) -> Self { Self(Rc::new(value)) }
    pub fn downcast_ref<T: 'static>(&self) -> Option<&T> { self.0.downcast_ref() }
}
impl std::fmt::Debug for ExtrinsicObject {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ExtrinsicObject(..)")
    }
}
impl sealed::Sealed for ExtrinsicObject {}
impl Carrier for ExtrinsicObject {
    fn pack(&self) -> Result<Value> {
        with_reference(Rc::new(self.clone()), None, |reference|
            value(|| unsafe { odp_host_object(RUST_RUNTIME, reference) }))
    }
    fn unpack(v: &Value) -> Result<Self> {
        let token = status(|out| unsafe { odp_host_token(v.ptr(), RUST_RUNTIME, out) })?;
        if token == 0 { return Err(Error::FFI); }
        // Only the Rust adapter issues RUST_RUNTIME references; v owns
        // the corresponding Rc until unpack has cloned the host value.
        Ok(unsafe { (&*(token as usize as *const Self)).clone() })
    }
}

fn descriptor(identifier: String, value: ExtrinsicObject) -> Result<Value> {
    ExtrinsicObject::new((identifier, value)).pack()
}
fn descriptor_parts(v: &Value) -> Result<(String, ExtrinsicObject)> {
    ExtrinsicObject::unpack(v)?.downcast_ref::<(String, ExtrinsicObject)>()
        .cloned().ok_or(Error::Type)
}

/// A trusted domain whose pure membership predicate operates on host values.
#[derive(Clone)]
pub struct UserDomain {
    handle: Rc<NativeDomain>,
    identifier: String,
    descriptor: ExtrinsicObject,
}
impl UserDomain {
    fn from_raw(p: *mut odp_domain) -> Result<Self> {
        let handle = Rc::new(NativeDomain::new(p)?);
        let d = value(|| unsafe { odp_user_domain_descriptor(handle.ptr()) })?;
        let (identifier, descriptor) = descriptor_parts(&d)?;
        Ok(Self { handle, identifier, descriptor })
    }
    pub fn identifier(&self) -> &str { &self.identifier }
    pub fn descriptor(&self) -> &ExtrinsicObject { &self.descriptor }
}
impl std::fmt::Debug for UserDomain {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("UserDomain").field(&self.identifier).finish()
    }
}
impl PartialEq for UserDomain {
    fn eq(&self, other: &Self) -> bool {
        status(|out| unsafe { odp_domain_equal(self.handle.ptr(), other.handle.ptr(), out) })
            .is_ok_and(|same| same != 0)
    }
}
impl sealed::Sealed for UserDomain {}
impl Domain for UserDomain {
    type Carrier = ExtrinsicObject;
    fn native_domain(&self) -> Result<NativeDomain> {
        NativeDomain::new(native(|| unsafe { odp_domain_retain(self.handle.ptr()) })?)
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        Self::from_raw(native(|| unsafe { odp_space_domain(s.ptr()) })?)
    }
}
/// Reuse the returned descriptor for composition. Equal display names are
/// not enough to establish compatibility. Membership must be pure and sound.
pub fn user_domain(
    identifier: impl Into<String>, descriptor_value: ExtrinsicObject,
    member: impl Fn(&ExtrinsicObject) -> Result<bool> + 'static,
) -> Result<UserDomain> {
    let d = descriptor(identifier.into(), descriptor_value)?;
    with_callback(move |v| member(&ExtrinsicObject::unpack(v)?)?.pack(), |callback| {
        UserDomain::from_raw(native(|| unsafe { odp_user_domain(d.ptr(), callback) })?)
    })
}

#[derive(Clone)]
pub struct UserMetric {
    handle: Rc<Value>,
    identifier: String,
    descriptor: ExtrinsicObject,
}
impl UserMetric {
    fn from_raw(p: *mut odp_value) -> Result<Self> {
        let handle = Rc::new(Value::new(p)?);
        let d = value(|| unsafe { odp_user_metric_descriptor(handle.ptr()) })?;
        let (identifier, descriptor) = descriptor_parts(&d)?;
        Ok(Self { handle, identifier, descriptor })
    }
    pub fn identifier(&self) -> &str { &self.identifier }
    pub fn descriptor(&self) -> &ExtrinsicObject { &self.descriptor }
}
impl std::fmt::Debug for UserMetric {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("UserMetric").field(&self.identifier).finish()
    }
}
impl PartialEq for UserMetric {
    fn eq(&self, other: &Self) -> bool {
        status(|out| unsafe { odp_user_metric_equal(self.handle.ptr(), other.handle.ptr(), out) })
            .is_ok_and(|same| same != 0)
    }
}
impl sealed::Sealed for UserMetric {}
impl Metric for UserMetric {
    type Distance = ExtrinsicObject;
    const SELECTOR: u8 = 255;
    fn native_space<D: Domain>(&self, domain: D) -> Result<NativeSpace> {
        let d = domain.native_domain()?;
        NativeSpace::new(native(|| unsafe { odp_user_space_new(d.ptr(), self.handle.ptr()) })?)
    }
    fn read(s: &NativeSpace) -> Result<Self> {
        Self::from_raw(native(|| unsafe { odp_space_user_metric(s.ptr()) })?)
    }
}
/// The comparison must be pure: true means adjacency at a implies adjacency
/// at b. A trusted custom metric does not certify any native noise mechanism.
pub fn user_distance(
    identifier: impl Into<String>, descriptor_value: ExtrinsicObject,
    le: impl Fn(&ExtrinsicObject, &ExtrinsicObject) -> Result<bool> + 'static,
) -> Result<UserMetric> {
    let d = descriptor(identifier.into(), descriptor_value)?;
    with_callback(move |v| {
        let (a, b) = <(ExtrinsicObject, ExtrinsicObject)>::unpack(v)?;
        le(&a, &b)?.pack()
    }, |callback| UserMetric::from_raw(native(|| unsafe { odp_user_metric(d.ptr(), callback) })?))
}

impl PrivacyGuarantee {
    /// Empty set of asserted bounds.
    pub fn empty() -> Result<Self> {
        Ok(Self(value(|| unsafe { odp_guarantee_new() })?))
    }
    /// Assert a valid symmetric approximate-DP bound. The caller supplies
    /// the proof of privacy, not the library.
    pub fn with_approx_dp(&self, epsilon: f64, delta: f64) -> Result<Self> {
        Ok(Self(value(|| unsafe {
            odp_guarantee_with_approx_dp(self.0.ptr(), epsilon.to_bits(), delta.to_bits())
        })?))
    }
    /// Assert a valid symmetric approximate-zCDP bound.
    pub fn with_zcdp(&self, rho: f64, delta: f64) -> Result<Self> {
        Ok(Self(value(|| unsafe {
            odp_guarantee_with_zcdp(self.0.ptr(), rho.to_bits(), delta.to_bits())
        })?))
    }
}

/// Assert that the function is pure, total on its domain, and stable under
/// the supplied map. Runtime membership and compatibility are still checked.
pub fn make_user_transformation<DI: Domain, MI: Metric, DO: Domain, MO: Metric>(
    input_domain: DI, input_metric: MI, output_domain: DO, output_metric: MO,
    function: impl Fn(&DI::Carrier) -> Result<DO::Carrier> + 'static,
    stability_map: impl Fn(&MI::Distance) -> Result<MO::Distance> + 'static,
) -> Result<Transformation<DI, MI, DO, MO>> {
    let input = Space::new(input_domain, input_metric)?;
    let output = Space::new(output_domain, output_metric)?;
    with_callback(move |v| function(&DI::Carrier::unpack(v)?)?.pack(), |evaluate| {
        with_callback(move |v| stability_map(&MI::Distance::unpack(v)?)?.pack(), |map| {
            Transformation::from_raw(native(|| unsafe {
                odp_make_extrinsic_transformation(input.0.ptr(), output.0.ptr(), evaluate, map)
            })?)
        })
    })
}

/// Trusted randomized function. The supplied privacy map covers all
/// observable behavior, including failures and callable or mutable releases.
/// If T is UserQueryable it covers the entire adaptive transcript.
pub fn make_user_measurement<D: Domain, M: Metric, T: Carrier>(
    input_domain: D, input_metric: M,
    function: impl Fn(&D::Carrier) -> Result<T> + 'static,
    privacy_map: impl Fn(&M::Distance) -> Result<PrivacyGuarantee> + 'static,
) -> Result<Measurement<D, M, T>> {
    let input = Space::new(input_domain, input_metric)?;
    with_callback(move |v| function(&D::Carrier::unpack(v)?)?.pack(), |evaluate| {
        with_callback(move |v| Ok(privacy_map(&M::Distance::unpack(v)?)?.0), |map| {
            let p = native(|| unsafe {
                if std::any::TypeId::of::<T>() == std::any::TypeId::of::<UserQueryable>() {
                    odp_make_extrinsic_queryable_measurement(input.0.ptr(), evaluate, map)
                } else {
                    odp_make_extrinsic_measurement(input.0.ptr(), evaluate, map)
                }
            })?;
            Measurement::from_raw(p)
        })
    })
}

/// A trusted interactive transition, distinct from native budget queryables.
pub struct UserQueryable(Value);
impl UserQueryable {
    pub fn eval(&self, query: &ExtrinsicObject) -> Result<ExtrinsicObject> {
        let q = query.pack()?;
        ExtrinsicObject::unpack(&Value::new(result(|out| unsafe {
            odp_user_queryable_eval(self.0.ptr(), q.ptr(), out)
        })?)?)
    }
}
impl sealed::Sealed for UserQueryable {}
impl Carrier for UserQueryable {
    fn pack(&self) -> Result<Value> { value(|| unsafe { odp_value_retain(self.0.ptr()) }) }
    fn unpack(v: &Value) -> Result<Self> {
        Ok(Self(value(|| unsafe { odp_value_retain(v.ptr()) })?))
    }
}
/// The transition must satisfy the interactive privacy contract of any
/// measurement releasing it. The public query interface has no internal flag.
pub fn new_queryable(
    transition: impl FnMut(&ExtrinsicObject) -> Result<ExtrinsicObject> + 'static,
) -> Result<UserQueryable> {
    let transition = RefCell::new(transition);
    with_callback(move |v| {
        let query = ExtrinsicObject::unpack(v)?;
        transition.try_borrow_mut().map_err(|_| Error::Callback)?(&query)?.pack()
    }, |callback| Ok(UserQueryable(value(|| unsafe { odp_new_user_queryable(callback) })?)))
}
