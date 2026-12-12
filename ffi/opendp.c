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
