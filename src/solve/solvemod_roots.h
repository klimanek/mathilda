/*
 * solvemod_roots.h -- the roots of a univariate integer polynomial in Z/nZ.
 *
 * n is any integer >= 2.  Small moduli are enumerated.  A large one is
 * factored and the roots found by FLINT (equal-degree splitting modulo each
 * prime, Hensel lifting to the prime powers, the Chinese remainder theorem);
 * without FLINT a linear polynomial is still solved for every n.
 */
#ifndef SOLVEMOD_ROOTS_H
#define SOLVEMOD_ROOTS_H

#include <gmp.h>
#include <stdbool.h>
#include <stddef.h>

/* More solutions than this are not listed: the caller stays unevaluated. */
#define SOLVEMOD_MAX_SOLS 200000

/* The roots in [0, n) of c[0] + c[1] x + ... + c[len-1] x^(len-1) mod n,
 * ascending, in a malloc'ed array of initialised mpz_t (release it with
 * solvemod_roots_free).  The polynomial must not vanish identically mod n.
 * False when the method declines: too many roots, or a large modulus that
 * could not be factored or (without FLINT) a non-linear polynomial. */
bool solvemod_roots(const mpz_t* c, size_t len, const mpz_t n, mpz_t** roots, size_t* count);

void solvemod_roots_free(mpz_t* roots, size_t count);

#endif
