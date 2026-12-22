#include "opendp.h"
#include "pure_core.h"
#include "pure_core_lean.h"
#include <lean/lean.h>
/* leanc's bundled C headers omit stdlib.h. Use the libc allocation ABI. */
extern void *malloc(size_t);
extern void free(void *);
/* The build checks these declarations against each emitting C module. */
#include "lean-exports.h"
/* Only the C API is public; proof-time initialization is not linked. */
#undef LEAN_EXPORT
#define LEAN_EXPORT __attribute__((visibility("default")))

extern lean_object *runtime_initialize_opendp_OpenDP(uint8_t builtin);
extern void lean_io_mark_end_initialization(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

static lean_external_class *callback_class;

static void callback_finalize(void *data) {
    odp_callback *callback = data;
    callback->release(callback->context);
    free(callback);
}

/* The context is a foreign object, not a Lean reference. */
static void callback_foreach(void *data, b_lean_obj_arg f) {
    (void)data;
    (void)f;
}

/* The caller serializes initialization before starting other threads. */
LEAN_EXPORT int odp_init(void) {
    lean_initialize_thread();
    lean_object *result = runtime_initialize_opendp_OpenDP(1);
    int ok = lean_io_result_is_ok(result);
    if (!ok) lean_io_result_show_error(result);
    lean_dec(result);
    if (ok) {
        callback_class = lean_register_external_class(callback_finalize, callback_foreach);
        lean_io_mark_end_initialization();
    }
    return ok ? 0 : 1;
}
LEAN_EXPORT void odp_thread_attach(void) { lean_initialize_thread(); }
LEAN_EXPORT void odp_thread_detach(void) { lean_finalize_thread(); }

/* Mark the complete object graph before handing it to foreign callers.
 * Any previously shared descendants already have atomic reference counts. */
static lean_object *publish(lean_object *p) {
    if (p) lean_mark_mt(p);
    return p;
}

static lean_object *take_some(lean_object *option) {
    if (lean_is_scalar(option)) return NULL;
    lean_object *value = lean_ctor_get(option, 0);
    lean_inc(value);
    lean_dec(option);
    return value;
}

/* Except UInt64 A has error/ok constructors, each with one boxed field.
 * Preserve the error status, and transfer ownership of successful values. */
static lean_object *take_except(lean_object *result, int *status) {
    lean_object *value = lean_ctor_get(result, 0);
    if (lean_obj_tag(result) == 0) {
        *status = (int)lean_unbox_uint64(value);
        lean_dec(result);
        return NULL;
    }
    *status = 0;
    lean_inc(value);
    lean_dec(result);
    return value;
}

static int read_option(lean_object *result, uint64_t *out) {
    if (lean_is_scalar(result)) return 1;
    *out = lean_unbox_uint64(lean_ctor_get(result, 0));
    lean_dec(result);
    return 0;
}

/* Current Lean IO exports take no world argument (checked by C compilation). */
static lean_object *take_eio(lean_object *result, int *status) {
    if (!lean_io_result_is_ok(result)) {
        *status = (int)lean_unbox_uint64(lean_io_result_get_error(result));
        lean_dec(result);
        return NULL;
    }
    *status = 0;
    lean_object *value = lean_io_result_get_value(result);
    lean_inc(value);
    lean_dec(result);
    return value;
}

/* Pure-core IO calls are BaseIO: Lean returns the tagged value directly. */
LEAN_EXPORT odp_pure_handle *odp_pure_open(uint64_t x, uint64_t d, const char *outer, const char *inner) {
    if (!outer) return NULL;
    lean_object *a = lean_mk_string(outer), *b = lean_mk_string(inner ? inner : "");
    return (odp_pure_handle *)publish(take_some(odp_pure_lean_open(x, d, a, b)));
}
LEAN_EXPORT odp_pure_reply *odp_pure_submit(const odp_pure_handle *h, uint64_t scale, uint8_t failure) {
    lean_inc((lean_object *)h);
    return (odp_pure_reply *)publish(odp_pure_lean_submit((lean_object *)h, scale, failure));
}
LEAN_EXPORT odp_pure_reply *odp_pure_report(const odp_pure_handle *h, uint64_t d) {
    lean_inc((lean_object *)h);
    return (odp_pure_reply *)publish(odp_pure_lean_report((lean_object *)h, d));
}
LEAN_EXPORT uint8_t odp_pure_tag(const odp_pure_reply *r) {
    lean_inc((lean_object *)r);
    return odp_pure_lean_tag((lean_object *)r);
}
LEAN_EXPORT odp_pure_handle *odp_pure_child(const odp_pure_reply *r) {
    lean_inc((lean_object *)r);
    return (odp_pure_handle *)publish(take_some(odp_pure_lean_child((lean_object *)r)));
}
LEAN_EXPORT const char *odp_pure_text(const odp_pure_reply *r) {
    lean_inc((lean_object *)r);
    lean_object *text = take_some(odp_pure_lean_text((lean_object *)r));
    if (!text) return NULL;
    const char *bytes = lean_string_cstr(text);
    lean_dec(text); /* the reply still owns the string */
    return bytes;
}
LEAN_EXPORT void odp_pure_free(odp_pure_handle *h) { if (h) lean_dec((lean_object *)h); }
LEAN_EXPORT void odp_pure_reply_free(odp_pure_reply *r) { if (r) lean_dec((lean_object *)r); }

/* Lean calls the closure with owned references to its context and input.
 * The foreign function borrows the input and returns an owned Value. */
static lean_obj_res callback_apply(lean_obj_arg context, lean_obj_arg input) {
    odp_callback *callback = lean_get_external_data(context);
    odp_value *result = callback->invoke(callback->context, (const odp_value *)publish(input));
    lean_dec(input);
    lean_dec(context);
    if (!result) return lean_box(0);
    lean_object *some = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(some, 0, (lean_object *)result);
    return some;
}

/* A first-class IO closure takes a boxed world argument. */
static lean_obj_res callback_apply_io(lean_obj_arg context, lean_obj_arg input, lean_obj_arg world) {
    lean_dec(world);
    return lean_io_result_mk_ok(callback_apply(context, input));
}

static lean_object *foreign_context(const odp_callback *callback) {
    if (!callback || !callback->retain || !callback->release) return NULL;
    odp_callback *copy = malloc(sizeof(*copy));
    if (!copy) return NULL;
    *copy = *callback;
    copy->retain(copy->context);
    return lean_alloc_external(callback_class, copy);
}

static lean_object *make_callback(const odp_callback *callback, int effectful) {
    if (!callback || !callback->invoke) return NULL;
    lean_object *context = foreign_context(callback);
    if (!context) return NULL;
    lean_object *closure = effectful
        ? lean_alloc_closure((void *)callback_apply_io, 3, 1)
        : lean_alloc_closure((void *)callback_apply, 2, 1);
    lean_closure_set(closure, 0, context);
    return closure;
}

/* An opaque reference has no executable foreign transition. Its token
 * remains valid as long as the native Value owns this context. */
static lean_obj_res host_reference_apply(lean_obj_arg context, lean_obj_arg unit) {
    odp_callback *reference = lean_get_external_data(context);
    uint64_t token = (uint64_t)(uintptr_t)reference->context;
    lean_dec(unit);
    lean_dec(context);
    return lean_box_uint64(token);
}

static lean_object *make_host_reference(const odp_callback *reference) {
    lean_object *context = foreign_context(reference);
    if (!context) return NULL;
    lean_object *closure = lean_alloc_closure((void *)host_reference_apply, 2, 1);
    lean_closure_set(closure, 0, context);
    return closure;
}

#include "wrappers.inc"

/* Float's logical model identifies all NaNs. Match the scalar interchange's
 * canonical encoding without routing every ordinary element through Lean.
 * Source and destination are distinct; this loop can be vectorized. */
static void copy_floats(double *restrict out, const double *restrict data, size_t n) {
    uint64_t bits = lean_float_to_bits(__builtin_nan(""));
    double nan;
    __builtin_memcpy(&nan, &bits, sizeof(nan));
    for (size_t i = 0; i < n; ++i)
        out[i] = __builtin_isnan(data[i]) ? nan : data[i];
}

LEAN_EXPORT odp_value *odp_value_array(const double *data, size_t n) {
    if ((n && !data) || lean_alloc_sarray_would_overflow(sizeof(double), n)) return NULL;
    lean_object *array = lean_alloc_sarray(sizeof(double), n, n);
    if (n) copy_floats(lean_float_array_cptr(array), data, n);
    return (odp_value *)publish(odp_lean_value_array(array));
}
LEAN_EXPORT int odp_value_copy_array(const odp_value *v, double *out, size_t n) {
    if (!v || (n && !out)) return 2;
    lean_inc((lean_object *)v);
    lean_object *array = take_some(odp_lean_value_as_array((lean_object *)v));
    if (!array) return 1;
    int ok = lean_sarray_size(array) == n;
    if (ok && n) copy_floats(out, lean_float_array_cptr(array), n);
    lean_dec(array);
    return ok ? 0 : 1;
}

// Only the interchange buffer is fixed width. Lean validates all output words
// before the caller's buffer is touched.
static odp_value *pack_words(const uint64_t *data, size_t n,
                             lean_object *(*pack)(lean_object *)) {
    if ((n && !data) || n > (SIZE_MAX - sizeof(lean_array_object)) / sizeof(lean_object *))
        return NULL;
    lean_object *array = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; ++i)
        lean_array_set_core(array, i, lean_box_uint64(data[i]));
    return (odp_value *)publish(pack(array));
}

static int copy_words(const odp_value *v, uint64_t *out, size_t n,
                      lean_object *(*convert)(lean_object *)) {
    if (!v || (n && !out)) return 2;
    lean_inc((lean_object *)v);
    int status;
    lean_object *array = take_except(convert((lean_object *)v), &status);
    if (status) return status;
    int ok = lean_array_size(array) == n;
    if (ok)
        for (size_t i = 0; i < n; ++i)
            out[i] = lean_unbox_uint64(lean_array_cptr(array)[i]);
    lean_dec(array);
    return ok ? 0 : 1;
}

static lean_obj_res pack_f32_words(lean_obj_arg xs) {
    return take_some(odp_lean_value_f32_array(xs));
}

LEAN_EXPORT odp_value *odp_value_f32_array(const uint64_t *data, size_t n) {
    return pack_words(data, n, pack_f32_words);
}

LEAN_EXPORT int odp_value_copy_f32_array(const odp_value *v, uint64_t *out, size_t n) {
    return copy_words(v, out, n, odp_lean_value_as_f32_array);
}

LEAN_EXPORT odp_value *odp_value_int64_array(const uint64_t *data, size_t n) {
    return pack_words(data, n, odp_lean_value_int64_array);
}
LEAN_EXPORT odp_value *odp_value_nat64_array(const uint64_t *data, size_t n) {
    return pack_words(data, n, odp_lean_value_nat64_array);
}
LEAN_EXPORT int odp_value_copy_int64_array(const odp_value *v, uint64_t *out, size_t n) {
    return copy_words(v, out, n, odp_lean_value_as_int64_array);
}
LEAN_EXPORT int odp_value_copy_nat64_array(const odp_value *v, uint64_t *out, size_t n) {
    return copy_words(v, out, n, odp_lean_value_as_nat64_array);
}

/* Convert borrowed measurement handles to an owned Lean array. */
LEAN_EXPORT int odp_measure_compose(const odp_measurement *const *data, size_t n, odp_measurement **out) {
    if (!out || (n && !data) || n > (SIZE_MAX - sizeof(lean_array_object)) / sizeof(lean_object *))
        return 2;
    for (size_t i = 0; i < n; ++i)
        if (!data[i]) return 2;
    lean_object *array = lean_alloc_array(n, n);
    for (size_t i = 0; i < n; ++i) {
        lean_object *m = (lean_object *)data[i];
        lean_inc(m);
        lean_array_set_core(array, i, m);
    }
    int status;
    lean_object *result = take_except(odp_lean_measure_compose(array), &status);
    if (status) return status;
    *out = (odp_measurement *)publish(result);
    return 0;
}
