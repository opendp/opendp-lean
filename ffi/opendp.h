#ifndef OPENDP_H
#define OPENDP_H

#include <stdint.h>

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

#ifdef __cplusplus
}
#endif
#endif
