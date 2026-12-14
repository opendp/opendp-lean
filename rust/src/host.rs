//! Shared thread-local host values and callback ownership.

use super::{sealed, Carrier, Error, Result, Value, odp_callback, odp_host_object,
    odp_host_token, odp_value, odp_value_retain, status, value};
use std::{any::Any, ffi::c_void, panic::{catch_unwind, AssertUnwindSafe}, rc::Rc};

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
pub(super) fn with_callback<F: Fn(&Value) -> Result<Value> + 'static, R>(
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

