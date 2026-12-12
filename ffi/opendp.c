#include "opendp.h"
#include <lean/lean.h>

extern lean_object *initialize_opendp_OpenDP(uint8_t builtin);
extern void lean_io_mark_end_initialization(void);
extern lean_obj_res odp_lean_shift(uint64_t);
extern lean_obj_res odp_lean_clamp(uint64_t);
extern lean_obj_res odp_lean_chain(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_eval(lean_obj_arg, uint64_t);
extern lean_obj_res odp_lean_map(lean_obj_arg, uint64_t);

LEAN_EXPORT int odp_init(void) {
    lean_object *result = initialize_opendp_OpenDP(1);
    int ok = lean_io_result_is_ok(result);
    if (!ok) lean_io_result_show_error(result);
    lean_dec(result);
    if (ok) lean_io_mark_end_initialization();
    return ok ? 0 : 1;
}

LEAN_EXPORT odp_transformation * odp_shift(uint64_t k) {
    return (odp_transformation *)odp_lean_shift(k);
}

LEAN_EXPORT odp_transformation * odp_clamp(uint64_t k) {
    return (odp_transformation *)odp_lean_clamp(k);
}

LEAN_EXPORT odp_transformation * odp_chain(const odp_transformation *first,
                              const odp_transformation *second) {
    if (!first || !second) return NULL;
    lean_inc((lean_object *)first);
    lean_inc((lean_object *)second);
    return (odp_transformation *)odp_lean_chain(
        (lean_object *)first, (lean_object *)second);
}

static int read_option(lean_object *result, uint64_t *out) {
    if (lean_is_scalar(result)) return 1; /* none */
    *out = lean_unbox_uint64(lean_ctor_get(result, 0));
    lean_dec(result);
    return 0;
}

LEAN_EXPORT int odp_eval(const odp_transformation *t, uint64_t x, uint64_t *out) {
    if (!t || !out) return 2;
    lean_inc((lean_object *)t);
    return read_option(odp_lean_eval((lean_object *)t, x), out);
}

LEAN_EXPORT int odp_map(const odp_transformation *t, uint64_t d, uint64_t *out) {
    if (!t || !out) return 2;
    lean_inc((lean_object *)t);
    return read_option(odp_lean_map((lean_object *)t, d), out);
}

LEAN_EXPORT void odp_free(odp_transformation *t) {
    if (t) lean_dec((lean_object *)t);
}

/* The shim knows Lean representation/ownership, not mathematical types. */
/* leanc's bundled sysroot does not ship string.h. */
extern lean_obj_res odp_lean_dyn_count(lean_obj_arg);
extern lean_obj_res odp_lean_dyn_clamp(uint64_t);
extern lean_obj_res odp_lean_dyn_identity_array(lean_obj_arg);
extern lean_obj_res odp_lean_dyn_chain(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_dyn_invoke(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_dyn_map(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_value_nat(uint64_t);
extern lean_obj_res odp_lean_value_array(lean_obj_arg);
extern lean_obj_res odp_lean_value_as_nat(lean_obj_arg);
extern lean_obj_res odp_lean_value_as_array(lean_obj_arg);

static lean_object *take_some(lean_object *option) {
    if (lean_is_scalar(option)) return NULL;
    lean_object *value = lean_ctor_get(option, 0);
    lean_inc(value);
    lean_dec(option);
    return value;
}

LEAN_EXPORT odp_dynamic *odp_dyn_count(void) {
    return (odp_dynamic *)odp_lean_dyn_count(lean_box(0));
}
LEAN_EXPORT odp_dynamic *odp_dyn_clamp(uint64_t k) {
    return (odp_dynamic *)odp_lean_dyn_clamp(k);
}
LEAN_EXPORT odp_dynamic *odp_dyn_identity_array(void) {
    return (odp_dynamic *)odp_lean_dyn_identity_array(lean_box(0));
}
LEAN_EXPORT odp_dynamic *odp_dyn_chain(const odp_dynamic *p, const odp_dynamic *q) {
    if (!p || !q) return NULL;
    lean_inc((lean_object *)p);
    lean_inc((lean_object *)q);
    return (odp_dynamic *)take_some(odp_lean_dyn_chain((lean_object *)p, (lean_object *)q));
}
LEAN_EXPORT odp_value *odp_dyn_invoke(const odp_dynamic *p, const odp_value *v) {
    if (!p || !v) return NULL;
    lean_inc((lean_object *)p);
    lean_inc((lean_object *)v);
    return (odp_value *)take_some(odp_lean_dyn_invoke((lean_object *)p, (lean_object *)v));
}
LEAN_EXPORT odp_value *odp_dyn_map(const odp_dynamic *p, const odp_value *d) {
    if (!p || !d) return NULL;
    lean_inc((lean_object *)p);
    lean_inc((lean_object *)d);
    return (odp_value *)take_some(odp_lean_dyn_map((lean_object *)p, (lean_object *)d));
}
LEAN_EXPORT void odp_dyn_free(odp_dynamic *p) {
    if (p) lean_dec((lean_object *)p);
}
LEAN_EXPORT odp_value *odp_value_nat(uint64_t n) {
    return (odp_value *)odp_lean_value_nat(n);
}
LEAN_EXPORT odp_value *odp_value_array(const double *data, size_t n) {
    if ((n && !data) || lean_alloc_sarray_would_overflow(sizeof(double), n)) return NULL;
    lean_object *array = lean_alloc_sarray(sizeof(double), n, n);
    if (n) __builtin_memcpy(lean_float_array_cptr(array), data, n * sizeof(double));
    return (odp_value *)odp_lean_value_array(array);
}
LEAN_EXPORT int odp_value_as_nat(const odp_value *v, uint64_t *out) {
    if (!v || !out) return 2;
    lean_inc((lean_object *)v);
    return read_option(odp_lean_value_as_nat((lean_object *)v), out);
}
LEAN_EXPORT int odp_value_copy_array(const odp_value *v, double *out, size_t n) {
    if (!v || (n && !out)) return 2;
    lean_inc((lean_object *)v);
    lean_object *array = take_some(odp_lean_value_as_array((lean_object *)v));
    if (!array) return 1;
    int ok = lean_sarray_size(array) == n;
    if (ok && n) __builtin_memcpy(out, lean_float_array_cptr(array), n * sizeof(double));
    lean_dec(array);
    return ok ? 0 : 1;
}
LEAN_EXPORT void odp_value_free(odp_value *v) {
    if (v) lean_dec((lean_object *)v);
}

extern lean_obj_res odp_lean_dyn_identity_output(lean_obj_arg);
extern lean_obj_res odp_lean_dyn_nonzero(lean_obj_arg);
extern lean_obj_res odp_lean_rr(lean_obj_arg);
extern lean_obj_res odp_lean_then_measurement(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_measure_seeded(lean_obj_arg, lean_obj_arg, uint8_t);
extern lean_obj_res odp_lean_measure_map(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_value_bool(uint8_t);
extern lean_obj_res odp_lean_value_as_bool(lean_obj_arg);
extern lean_obj_res odp_lean_value_pair(lean_obj_arg, lean_obj_arg);
extern lean_obj_res odp_lean_value_first(lean_obj_arg);
extern lean_obj_res odp_lean_value_second(lean_obj_arg);

LEAN_EXPORT odp_dynamic *odp_dyn_identity_output(const odp_dynamic *p) {
    if (!p) return NULL;
    lean_inc((lean_object *)p);
    return (odp_dynamic *)odp_lean_dyn_identity_output((lean_object *)p);
}
LEAN_EXPORT odp_dynamic *odp_dyn_nonzero(const odp_dynamic *p) {
    if (!p) return NULL;
    lean_inc((lean_object *)p);
    return (odp_dynamic *)take_some(odp_lean_dyn_nonzero((lean_object *)p));
}
LEAN_EXPORT odp_measurement *odp_rr(void) {
    return (odp_measurement *)odp_lean_rr(lean_box(0));
}
LEAN_EXPORT odp_measurement *odp_then_measurement(const odp_dynamic *p, const odp_measurement *q) {
    if (!p || !q) return NULL;
    lean_inc((lean_object *)p);
    lean_inc((lean_object *)q);
    return (odp_measurement *)take_some(odp_lean_then_measurement((lean_object *)p, (lean_object *)q));
}
LEAN_EXPORT odp_value *odp_measure_seeded(const odp_measurement *p, const odp_value *v, uint8_t seed) {
    if (!p || !v) return NULL;
    lean_inc((lean_object *)p);
    lean_inc((lean_object *)v);
    return (odp_value *)take_some(odp_lean_measure_seeded((lean_object *)p, (lean_object *)v, seed));
}
LEAN_EXPORT odp_value *odp_measure_map(const odp_measurement *p, const odp_value *d) {
    if (!p || !d) return NULL;
    lean_inc((lean_object *)p);
    lean_inc((lean_object *)d);
    return (odp_value *)take_some(odp_lean_measure_map((lean_object *)p, (lean_object *)d));
}
LEAN_EXPORT void odp_measure_free(odp_measurement *p) {
    if (p) lean_dec((lean_object *)p);
}
LEAN_EXPORT odp_value *odp_value_bool(uint8_t n) {
    return (odp_value *)odp_lean_value_bool(n);
}
LEAN_EXPORT int odp_value_as_bool(const odp_value *v, uint64_t *out) {
    if (!v || !out) return 2;
    lean_inc((lean_object *)v);
    return read_option(odp_lean_value_as_bool((lean_object *)v), out);
}
LEAN_EXPORT odp_value *odp_value_pair(const odp_value *a, const odp_value *b) {
    if (!a || !b) return NULL;
    lean_inc((lean_object *)a);
    lean_inc((lean_object *)b);
    return (odp_value *)odp_lean_value_pair((lean_object *)a, (lean_object *)b);
}
LEAN_EXPORT odp_value *odp_value_first(const odp_value *v) {
    if (!v) return NULL;
    lean_inc((lean_object *)v);
    return (odp_value *)take_some(odp_lean_value_first((lean_object *)v));
}
LEAN_EXPORT odp_value *odp_value_second(const odp_value *v) {
    if (!v) return NULL;
    lean_inc((lean_object *)v);
    return (odp_value *)take_some(odp_lean_value_second((lean_object *)v));
}
