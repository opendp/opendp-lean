/* R adapter to the generated public ABI; no Lean internals. */
#include <R.h>
#include <Rinternals.h>
#include <R_ext/Rdynload.h>
#include <R_ext/Visibility.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <inttypes.h>
#include <stdio.h>
#include "opendp.h"

static void arity(SEXP args, R_xlen_t n) {
    if (TYPEOF(args) != VECSXP || XLENGTH(args) != n)
        Rf_error("incorrect native argument count");
}
static void *handle(SEXP x, const char *kind) {
    if (TYPEOF(x) != EXTPTRSXP || R_ExternalPtrTag(x) != Rf_install(kind)
            || !R_ExternalPtrAddr(x))
        Rf_error("invalid or expired OpenDP %s handle", kind);
    return R_ExternalPtrAddr(x);
}
static SEXP new_handle(const char *kind, R_CFinalizer_t finalizer) {
    SEXP x = PROTECT(R_MakeExternalPtr(NULL, Rf_install(kind), R_NilValue));
    R_RegisterCFinalizerEx(x, finalizer, TRUE);
    UNPROTECT(1);
    return x;
}
static uint64_t word(SEXP x) {
    uint64_t result;
    if (TYPEOF(x) != RAWSXP || XLENGTH(x) != 8) Rf_error("expected an eight-byte word");
    memcpy(&result, RAW(x), 8);
    return result;
}
static void store_word(Rbyte *out, uint64_t value) { memcpy(out, &value, 8); }
static double number(SEXP x, R_xlen_t i) {
    if (TYPEOF(x) == REALSXP) {
        double v = REAL(x)[i];
        if (R_IsNA(v)) Rf_error("NA is not a native number");
        return v;
    }
    if (TYPEOF(x) == INTSXP && INTEGER(x)[i] != NA_INTEGER) return INTEGER(x)[i];
    Rf_error("expected a non-missing number");
    return 0;
}
static uint8_t byte(SEXP x) {
    if (XLENGTH(x) != 1) Rf_error("expected a byte");
    double v;
    if (TYPEOF(x) == LGLSXP && LOGICAL(x)[0] != NA_LOGICAL) v = LOGICAL(x)[0];
    else v = number(x, 0);
    if (!(v >= 0 && v <= 255 && floor(v) == v)) Rf_error("invalid byte");
    return (uint8_t)v;
}
/* Exact integer input: R doubles are accepted only in the safe integer
 * range; decimal strings cover every signed and unsigned 64-bit value. */
static uint64_t integer_word(SEXP x, R_xlen_t i, int sign) {
    uint64_t limit = sign ? INT64_MAX : UINT64_MAX, magnitude = 0;
    int neg = 0;
    if (TYPEOF(x) == STRSXP) {
        if (STRING_ELT(x, i) == NA_STRING) Rf_error("missing integer");
        const char *p = CHAR(STRING_ELT(x, i));
        if (*p == '-') { neg = 1; ++p; }
        if (neg && !sign) Rf_error("negative unsigned integer");
        if (neg) limit = UINT64_C(1) << 63;
        if (!*p) Rf_error("invalid integer");
        for (; *p; ++p) {
            if (*p < '0' || *p > '9' || magnitude > (limit - (*p - '0')) / 10)
                Rf_error("integer outside 64-bit range");
            magnitude = magnitude * 10 + (*p - '0');
        }
    } else {
        double v = number(x, i);
        if (!R_FINITE(v) || trunc(v) != v || fabs(v) > 9007199254740991.0
                || (!sign && v < 0))
            Rf_error("use a decimal string for integers outside the safe R numeric range");
        neg = v < 0;
        magnitude = (uint64_t)fabs(v);
    }
    return neg ? UINT64_C(0) - magnitude : magnitude;
}
static uint64_t float_word(SEXP x, R_xlen_t i, int single) {
    double v = number(x, i);
    if (single) {
        /* A finite double outside the float range cannot be narrowed in C. */
        if (R_FINITE(v) && fabs(v) > FLT_MAX) Rf_error("not exactly representable in binary32");
        float f = (float)v;
        uint32_t bits;
        if (!ISNAN(v) && (double)f != v) Rf_error("not exactly representable in binary32");
        memcpy(&bits, &f, 4);
        return bits;
    }
    uint64_t bits;
    memcpy(&bits, &v, 8);
    return bits;
}
static double float_value(uint64_t bits, int single) {
    if (single) {
        uint32_t w = (uint32_t)bits;
        float f;
        memcpy(&f, &w, 4);
        return f;
    }
    double v;
    memcpy(&v, &bits, 8);
    return v;
}
static uint64_t magnitude(uint64_t w, int sign) {
    return sign && (w >> 63) ? UINT64_C(0) - w : w;
}
static SEXP integers(const uint64_t *words, R_xlen_t n, int sign) {
    int wide = 0;
    for (R_xlen_t i = 0; i < n; ++i)
        if (magnitude(words[i], sign) > UINT64_C(9007199254740991)) wide = 1;
    SEXP result = PROTECT(Rf_allocVector(wide ? STRSXP : REALSXP, n));
    for (R_xlen_t i = 0; i < n; ++i) {
        uint64_t m = magnitude(words[i], sign);
        int neg = sign && (words[i] >> 63);
        if (wide) {
            char buf[32];
            snprintf(buf, sizeof(buf), "%s%" PRIu64, neg ? "-" : "", m);
            SET_STRING_ELT(result, i, Rf_mkChar(buf));
        } else REAL(result)[i] = neg ? -(double)m : (double)m;
    }
    UNPROTECT(1);
    return result;
}
static void status_error(const char *, int);
static void free_V(SEXP);
static void free_M(SEXP);
static SEXP bulk(const char *, SEXP);
/* Native closures retain an independent context; a temporary external
 * pointer owns the construction reference until the ABI call returns.
 * All R calls and finalization take place on the R interpreter thread. */
typedef struct {
    SEXP object;
    size_t refs;
} callback_context;
static void retain_callback(void *p) { ++((callback_context *)p)->refs; }
static void release_callback(void *p) {
    callback_context *ctx = p;
    if (--ctx->refs == 0) {
        if (ctx->object != R_NilValue) R_ReleaseObject(ctx->object);
        free(ctx);
    }
}
static void free_callback_owner(SEXP x) {
    callback_context *ctx = R_ExternalPtrAddr(x);
    if (ctx) release_callback(ctx);
    R_ClearExternalPtr(x);
}
static SEXP host_owner(SEXP object) {
    SEXP x = PROTECT(new_handle("callback", free_callback_owner));
    callback_context *ctx = malloc(sizeof(*ctx));
    if (!ctx) Rf_error("callback allocation failed");
    ctx->refs = 1;
    ctx->object = R_NilValue;
    R_SetExternalPtrAddr(x, ctx);
    if (object != R_NilValue) R_PreserveObject(object);
    ctx->object = object;
    UNPROTECT(1);
    return x;
}
static SEXP callback_owner(SEXP fn) {
    if (!Rf_isFunction(fn)) Rf_error("expected callback function");
    return host_owner(fn);
}
typedef struct {
    callback_context *ctx;
    const odp_value *input;
    odp_value *result;
} callback_call;
static void evaluate_callback(void *p) {
    callback_call *call = p;
    SEXP input = PROTECT(new_handle("V", free_V));
    R_SetExternalPtrAddr(input, odp_value_retain(call->input));
    SEXP expr = PROTECT(Rf_lang2(call->ctx->object, input));
    int error = 0;
    SEXP output = PROTECT(R_tryEvalSilent(expr, R_GlobalEnv, &error));
    if (!error && output != R_NilValue)
        call->result = odp_value_retain(handle(output, "V"));
    UNPROTECT(3);
}
static odp_value *invoke_callback(void *p, const odp_value *input) {
    callback_call call = {p, input, NULL};
    /* Do not longjmp across the Lean runtime on an R exception. */
    if (!R_ToplevelExec(evaluate_callback, &call)) return NULL;
    return call.result;
}
static odp_callback callback_spec(SEXP owner) {
    odp_callback cb = {R_ExternalPtrAddr(owner), invoke_callback, retain_callback, release_callback};
    return cb;
}
#include "r-dispatch.inc"

static SEXP bulk(const char *name, SEXP args) {
    if (!strcmp(name, "decode_host")) {
        arity(args, 1);
        uint64_t token = 0;
        int status = odp_host_token(handle(VECTOR_ELT(args, 0), "V"), 2, &token);
        if (status || !token) status_error(name, status ? status : 2);
        return ((callback_context *)(uintptr_t)token)->object;
    }
    if (!strcmp(name, "measure_compose")) {
        arity(args, 1);
        SEXP xs = VECTOR_ELT(args, 0);
        if (TYPEOF(xs) != VECSXP) Rf_error("expected measurements");
        R_xlen_t n = XLENGTH(xs);
        const odp_measurement **ms = (const odp_measurement **)R_alloc(n, sizeof(*ms));
        for (R_xlen_t i = 0; i < n; ++i) ms[i] = handle(VECTOR_ELT(xs, i), "M");
        SEXP result = PROTECT(new_handle("M", free_M));
        odp_measurement *m = NULL;
        int status = odp_measure_compose(ms, n, &m);
        if (status) status_error(name, status);
        R_SetExternalPtrAddr(result, m);
        UNPROTECT(1);
        return result;
    }
    if (!strcmp(name, "encode_bytes")) {
        arity(args, 1);
        SEXP x = VECTOR_ELT(args, 0);
        if (TYPEOF(x) != RAWSXP) Rf_error("expected raw bytes");
        SEXP result = PROTECT(new_handle("V", free_V));
        odp_value *v = odp_value_bytes(RAW(x), XLENGTH(x));
        if (!v) Rf_error("native byte allocation failed");
        R_SetExternalPtrAddr(result, v);
        UNPROTECT(1);
        return result;
    }
    if (!strcmp(name, "pack_signed_words")) {
        arity(args, 1);
        SEXP x = VECTOR_ELT(args, 0);
        if (Rf_isObject(x) || (TYPEOF(x) != REALSXP && TYPEOF(x) != INTSXP && TYPEOF(x) != STRSXP))
            Rf_error("expected an integer vector or exact integer strings");
        R_xlen_t n = XLENGTH(x);
        if (n > R_XLEN_T_MAX / 8) Rf_error("word buffer too long");
        SEXP out = PROTECT(Rf_allocVector(RAWSXP, 8*n));
        for (R_xlen_t i = 0; i < n; ++i) store_word(RAW(out)+8*i, integer_word(x, i, 1));
        UNPROTECT(1);
        return out;
    }
    if (!strcmp(name, "encode_words") || !strcmp(name, "encode_float_words")) {
        arity(args, 3);
        SEXP x = VECTOR_ELT(args, 0);
        int kind = byte(VECTOR_ELT(args, 1)), scalar = byte(VECTOR_ELT(args, 2));
        R_xlen_t n = XLENGTH(x);
        if (scalar && n != 1) Rf_error("expected scalar");
        int fl = !strcmp(name, "encode_float_words");
        if (Rf_isObject(x) || (TYPEOF(x) != REALSXP && TYPEOF(x) != INTSXP &&
                          (fl || TYPEOF(x) != STRSXP)))
            Rf_error("expected an unclassed numeric or integer-string vector");
        if (scalar) {
            uint64_t w = fl ? float_word(x, 0, kind) : integer_word(x, 0, kind);
            SEXP result = Rf_allocVector(RAWSXP, 8);
            store_word(RAW(result), w);
            return result;
        }
        SEXP result = PROTECT(new_handle("V", free_V));
        odp_value *v;
        if (fl && !kind) {
            const double *xs;
            if (TYPEOF(x) == REALSXP) {
                xs = REAL(x);
                for (R_xlen_t i = 0; i < n; ++i)
                    if (R_IsNA(xs[i])) Rf_error("NA is not a native number");
            } else {
                double *converted = (double *)R_alloc(n, sizeof(*converted));
                for (R_xlen_t i = 0; i < n; ++i) converted[i] = number(x, i);
                xs = converted;
            }
            v = odp_value_array(xs, n);
        } else {
            uint64_t *words = (uint64_t *)R_alloc(n, sizeof(*words));
            for (R_xlen_t i = 0; i < n; ++i)
                words[i] = fl ? float_word(x, i, kind) : integer_word(x, i, kind);
            v = fl ? odp_value_f32_array(words, n) : kind ?
                odp_value_int64_array(words, n) : odp_value_nat64_array(words, n);
        }
        if (!v) Rf_error("native array allocation failed");
        R_SetExternalPtrAddr(result, v);
        UNPROTECT(1);
        return result;
    }
    if (!strcmp(name, "decode_word")) {
        arity(args, 2);
        uint64_t w = word(VECTOR_ELT(args, 0));
        int kind = byte(VECTOR_ELT(args, 1));
        if (kind >= 2) return Rf_ScalarReal(float_value(w, kind == 3));
        return integers(&w, 1, kind);
    }
    if (!strcmp(name, "decode_array")) {
        arity(args, 2);
        const odp_value *v = handle(VECTOR_ELT(args, 0), "V");
        int kind = byte(VECTOR_ELT(args, 1));
        uint64_t n;
        int status = kind == 2 ? odp_value_array_len(v, &n) :
            kind == 3 ? odp_value_f32_array_len(v, &n) : odp_value_integer_list_len(v, &n);
        if (status) status_error(name, status);
        if (n > R_XLEN_T_MAX || n > SIZE_MAX / sizeof(uint64_t)) Rf_error("array too large");
        if (kind == 2) {
            SEXP result = PROTECT(Rf_allocVector(REALSXP, n));
            status = odp_value_copy_array(v, REAL(result), n);
            if (status) status_error(name, status);
            UNPROTECT(1);
            return result;
        }
        uint64_t *xs = (uint64_t *)R_alloc(n, sizeof(*xs));
        status = kind == 3 ? odp_value_copy_f32_array(v, xs, n) :
            kind == 1 ? odp_value_copy_int64_array(v, xs, n) : odp_value_copy_nat64_array(v, xs, n);
        if (status) status_error(name, status);
        if (kind < 2) return integers(xs, n, kind);
        SEXP result = Rf_allocVector(REALSXP, n);
        for (uint64_t i = 0; i < n; ++i) REAL(result)[i] = float_value(xs[i], 1);
        return result;
    }
    Rf_error("unsupported OpenDP R operation: %s", name);
    return R_NilValue;
}

static SEXP odp_r_call(SEXP name, SEXP args) {
    static int initialized = 0;
    if (TYPEOF(name) != STRSXP || XLENGTH(name) != 1) Rf_error("expected operation name");
    if (!initialized) {
        if (odp_init()) Rf_error("Lean runtime initialization failed");
        initialized = 1;
    }
    return dispatch(CHAR(STRING_ELT(name, 0)), args);
}
static const R_CallMethodDef methods[] = {
    {"odp_r_call", (DL_FUNC)&odp_r_call, 2}, {NULL, NULL, 0}
};
void attribute_visible R_init_opendplean(DllInfo *dll) {
    R_registerRoutines(dll, NULL, methods, NULL, NULL);
    R_useDynamicSymbols(dll, FALSE);
    R_forceSymbols(dll, TRUE);
}
