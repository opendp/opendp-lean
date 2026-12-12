#ifndef OPENDP_H
#define OPENDP_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Prototype ABI v0. Call init once on the calling thread before use.
 * All calls, including destruction, must occur on that thread.
 * Handles are owned by the caller and must be freed exactly once.
 * Chain borrows its inputs and returns an independently owned handle.
 * Eval/map return 0 on success, 1 on overflow, 2 on null arguments.
 * Output is untouched on failure.
 */
typedef struct odp_transformation odp_transformation;
int odp_init(void);
odp_transformation *odp_shift(uint64_t k);
odp_transformation *odp_clamp(uint64_t k);
odp_transformation *odp_chain(const odp_transformation *first,
                              const odp_transformation *second);
int odp_eval(const odp_transformation *t, uint64_t x, uint64_t *out);
int odp_map(const odp_transformation *t, uint64_t d, uint64_t *out);
void odp_free(odp_transformation *t);

/* Separate experimental ABI. Inputs are borrowed; all returned non-null
 * handles are owned. Callers must pass valid handles of the declared kind.
 * Array inputs are copied into immutable Lean-owned storage. */
typedef struct odp_dynamic odp_dynamic;
typedef struct odp_value odp_value;
odp_dynamic *odp_dyn_count(void);
odp_dynamic *odp_dyn_clamp(uint64_t k);
odp_dynamic *odp_dyn_identity_array(void);
odp_dynamic *odp_dyn_chain(const odp_dynamic *p, const odp_dynamic *q);
odp_value *odp_dyn_invoke(const odp_dynamic *p, const odp_value *v);
odp_value *odp_dyn_map(const odp_dynamic *p, const odp_value *d);
void odp_dyn_free(odp_dynamic *p);
odp_value *odp_value_nat(uint64_t n);
odp_value *odp_value_array(const double *data, size_t n);
int odp_value_as_nat(const odp_value *v, uint64_t *out);
int odp_value_copy_array(const odp_value *v, double *out, size_t n);
void odp_value_free(odp_value *v);

odp_dynamic *odp_dyn_identity_output(const odp_dynamic *p);
odp_dynamic *odp_dyn_nonzero(const odp_dynamic *p);
typedef struct odp_measurement odp_measurement;
odp_measurement *odp_rr(void);
odp_measurement *odp_then_measurement(const odp_dynamic *p, const odp_measurement *q);
/* TEST ONLY: caller-provided seed is not a private invocation. */
odp_value *odp_measure_seeded(const odp_measurement *p, const odp_value *v, uint8_t seed);
odp_value *odp_measure_map(const odp_measurement *p, const odp_value *d);
void odp_measure_free(odp_measurement *p);
odp_value *odp_value_bool(uint8_t n);
int odp_value_as_bool(const odp_value *v, uint64_t *out);
odp_value *odp_value_pair(const odp_value *a, const odp_value *b);
odp_value *odp_value_first(const odp_value *v);
odp_value *odp_value_second(const odp_value *v);

#ifdef __cplusplus
}
#endif
#endif
