/*
 * solvemod_roots.c -- see solvemod_roots.h.
 */
#include "solvemod_roots.h"

#include <stdint.h>
#include <stdlib.h>

#include "eval.h"
#include "expr.h"
#include "funcprog.h"      /* abort_protect_push / pop: evaluator-free kernel */
#include "sym_names.h"

#ifdef USE_FLINT
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <flint/fmpz_factor.h>
#include <flint/fmpz_mod.h>
#include <flint/fmpz_mod_poly.h>
#include <flint/fmpz_mod_poly_factor.h>
#endif

/* Up to this modulus the residues are tried one by one. */
#define ENUM_MAX 4096
/* ... and up to this one when nothing better is available. */
#define ENUM_MAX_FALLBACK 1000000

void solvemod_roots_free(mpz_t* roots, size_t count) {
    for (size_t i = 0; i < count; i++) mpz_clear(roots[i]);
    free(roots);
}

static int cmp_mpz(const void* a, const void* b) {
    return mpz_cmp(*(const mpz_t*)a, *(const mpz_t*)b);
}

/* Horner at every residue, in 64 bits: n < 2^31. */
static bool roots_by_enumeration(const mpz_t* c, size_t len, uint64_t n,
                                 mpz_t** roots, size_t* count) {
    uint64_t* a = (uint64_t*)malloc(len * sizeof(uint64_t));
    for (size_t i = 0; i < len; i++) a[i] = (uint64_t)mpz_fdiv_ui(c[i], (unsigned long)n);
    size_t cap = 0, k = 0;
    mpz_t* r = NULL;
    for (uint64_t x = 0; x < n && k <= SOLVEMOD_MAX_SOLS; x++) {
        uint64_t v = 0;
        for (size_t i = len; i-- > 0;) v = (v * x + a[i]) % n;
        if (v != 0) continue;
        if (k == cap) {
            cap = cap ? 2 * cap : 8;
            r = (mpz_t*)realloc(r, cap * sizeof(mpz_t));
        }
        mpz_init_set_ui(r[k++], (unsigned long)x);
    }
    free(a);
    if (k > SOLVEMOD_MAX_SOLS) { solvemod_roots_free(r, k); return false; }
    *roots = r;
    *count = k;
    return true;
}

/* b + a x == 0 mod n: with g = gcd(a, n), none unless g | b, else g roots. */
static bool roots_linear(const mpz_t b, const mpz_t a, const mpz_t n,
                         mpz_t** roots, size_t* count) {
    mpz_t g, m, x, t;
    mpz_init(g); mpz_init(m); mpz_init(x); mpz_init(t);
    mpz_gcd(g, a, n);
    bool ok = true;
    *roots = NULL;
    *count = 0;
    if (mpz_divisible_p(b, g)) {
        if (mpz_cmp_ui(g, SOLVEMOD_MAX_SOLS) > 0) ok = false;
        else {
            size_t k = (size_t)mpz_get_ui(g);
            mpz_divexact(m, n, g);
            mpz_divexact(t, a, g);
            if (mpz_cmp_ui(m, 1) == 0) mpz_set_ui(x, 0);
            else {
                mpz_invert(t, t, m);
                mpz_divexact(x, b, g);
                mpz_mul(x, x, t);
                mpz_neg(x, x);
                mpz_mod(x, x, m);
            }
            *roots = (mpz_t*)malloc(k * sizeof(mpz_t));
            for (size_t i = 0; i < k; i++) {
                mpz_init_set((*roots)[i], x);
                mpz_add(x, x, m);
            }
            *count = k;
        }
    }
    mpz_clear(g); mpz_clear(m); mpz_clear(x); mpz_clear(t);
    return ok;
}

#ifdef USE_FLINT
/* FactorInteger[n] as a FLINT factorisation; false when it is no complete
 * factorisation into small exponents. */
static bool factor_modulus(const mpz_t n, fmpz_factor_t fac) {
    Expr* f = eval_and_free(expr_new_function(expr_new_symbol("FactorInteger"),
        (Expr*[]){ expr_bigint_normalize(expr_new_bigint_from_mpz(n)) }, 1));
    bool ok = f && f->type == EXPR_FUNCTION && f->data.function.arg_count > 0
           && f->data.function.head->type == EXPR_SYMBOL
           && f->data.function.head->data.symbol.name == SYM_List;
    for (size_t i = 0; ok && i < f->data.function.arg_count; i++) {
        const Expr* pe = f->data.function.args[i];
        if (pe->type != EXPR_FUNCTION || pe->data.function.arg_count != 2
            || !expr_is_integer_like(pe->data.function.args[0])
            || pe->data.function.args[1]->type != EXPR_INTEGER) { ok = false; break; }
        mpz_t p;
        fmpz_t fp;
        mpz_init(p);
        fmpz_init(fp);
        expr_to_mpz(pe->data.function.args[0], p);
        fmpz_set_mpz(fp, p);
        _fmpz_factor_append(fac, fp, (ulong)pe->data.function.args[1]->data.integer);
        fmpz_clear(fp);
        mpz_clear(p);
    }
    if (f) expr_free(f);
    fac->sign = 1;
    return ok;
}

static bool roots_flint(const mpz_t* c, size_t len, const mpz_t n, mpz_t** roots, size_t* count) {
    fmpz_factor_t fac;
    fmpz_factor_init(fac);
    if (!factor_modulus(n, fac)) { fmpz_factor_clear(fac); return false; }

    abort_protect_push();
    fmpz_t fn, t;
    fmpz_init(fn);
    fmpz_init(t);
    fmpz_set_mpz(fn, n);
    fmpz_mod_ctx_t ctx;
    fmpz_mod_ctx_init(ctx, fn);
    fmpz_mod_poly_t f;
    fmpz_mod_poly_init(f, ctx);
    for (size_t i = 0; i < len; i++) {
        fmpz_set_mpz(t, c[i]);
        fmpz_mod_set_fmpz(t, t, ctx);
        fmpz_mod_poly_set_coeff_fmpz(f, (slong)i, t, ctx);
    }
    fmpz_mod_poly_factor_t r;
    fmpz_mod_poly_factor_init(r, ctx);
    bool ok = fmpz_mod_poly_roots_factored_with_length_limit(r, f, 0, SOLVEMOD_MAX_SOLS, fac, ctx) != 0;
    if (ok) {
        /* each root x is the monic factor X - x */
        *count = (size_t)r->num;
        *roots = (mpz_t*)malloc((*count ? *count : 1) * sizeof(mpz_t));
        for (size_t i = 0; i < *count; i++) {
            fmpz_mod_poly_get_coeff_fmpz(t, r->poly + i, 0, ctx);
            fmpz_mod_neg(t, t, ctx);
            mpz_init((*roots)[i]);
            fmpz_get_mpz((*roots)[i], t);
        }
        qsort(*roots, *count, sizeof(mpz_t), cmp_mpz);
    }
    fmpz_mod_poly_factor_clear(r, ctx);
    fmpz_mod_poly_clear(f, ctx);
    fmpz_mod_ctx_clear(ctx);
    fmpz_clear(fn);
    fmpz_clear(t);
    fmpz_factor_clear(fac);
    abort_protect_pop();
    return ok;
}
#endif

bool solvemod_roots(const mpz_t* c, size_t len, const mpz_t n, mpz_t** roots, size_t* count) {
    *roots = NULL;
    *count = 0;
    while (len > 0 && mpz_divisible_p(c[len - 1], n)) len--;
    if (len == 0) return false;              /* identically zero mod n */
    if (mpz_cmp_ui(n, ENUM_MAX) <= 0)
        return roots_by_enumeration(c, len, (uint64_t)mpz_get_ui(n), roots, count);
    if (len == 1) return true;               /* a non-zero constant */
    if (len == 2) return roots_linear(c[0], c[1], n, roots, count);
#ifdef USE_FLINT
    return roots_flint(c, len, n, roots, count);
#else
    if (mpz_cmp_ui(n, ENUM_MAX_FALLBACK) <= 0)
        return roots_by_enumeration(c, len, (uint64_t)mpz_get_ui(n), roots, count);
    (void)cmp_mpz;
    return false;
#endif
}
