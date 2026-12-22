#ifndef OPENDP_PURE_CORE_H
#define OPENDP_PURE_CORE_H

#include <stdint.h>

/* Experimental built-in ABI. Initialize and attach threads as in opendp.h.
 * Submit/report require serialized access to a handle. Distinct admitted
 * child handles own independent state. */
typedef struct odp_pure_handle odp_pure_handle;
typedef struct odp_pure_reply odp_pure_reply;

enum odp_pure_tag {
    ODP_PURE_RELEASED = 0,
    ODP_PURE_DENIED = 1,
    ODP_PURE_CHARGED_FAILURE = 2,
    ODP_PURE_INFRASTRUCTURE_FAILURE = 3,
    ODP_PURE_BUSY = 4
};

/* Input uses signed two's-complement bits; radii and scales are unsigned.
 * A budget is "dp:EPS" (pure DP) or "zcdp:RHO:DELTA" (approximate zCDP,
 * DELTA < 1), with exact rationals such as "3" or "1/10". A NULL or empty
 * inner budget opens one filter; otherwise submit(0, 0) admits a child
 * filter with the inner budget. Invalid budgets return NULL. Reports are
 * "EPS" or "RHO,DELTA". */
odp_pure_handle *odp_pure_open(uint64_t input, uint64_t radius, const char *outer, const char *inner);
odp_pure_reply *odp_pure_submit(const odp_pure_handle *h, uint64_t scale, uint8_t declared_failure);
odp_pure_reply *odp_pure_report(const odp_pure_handle *h, uint64_t radius);
uint8_t odp_pure_tag(const odp_pure_reply *r);
/* A released child is returned with its own reference. Text is borrowed
 * until the reply is freed and contains an exact integer or rational. */
odp_pure_handle *odp_pure_child(const odp_pure_reply *r);
const char *odp_pure_text(const odp_pure_reply *r);
void odp_pure_free(odp_pure_handle *h);
void odp_pure_reply_free(odp_pure_reply *r);

#endif
