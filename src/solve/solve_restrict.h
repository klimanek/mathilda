/*
 * solve_restrict.h -- a solution set over the Reals or the Integers restricted
 * to the Rationals or the Primes.
 *
 * Over the Rationals a statement with several unknowns or with parameters is
 * solved over the Reals, over the Primes one is solved over the Integers (or
 * the Reals).  That answer is complete; here a point with a coordinate provably
 * outside the domain is dropped, and a branch with a free unknown or a
 * parameter carries Element[..., dom] for them.  As over the Reals, the
 * parameters lie in the domain.
 */
#ifndef SOLVE_RESTRICT_H
#define SOLVE_RESTRICT_H

#include <stdbool.h>

#include "expr.h"

/* Restrict the rows of a Solve answer (consumed) to the domain symbol `dom`. */
Expr* solve_restrict_rows(Expr* sols, const Expr* dom);

/* Restrict a Reduce answer (consumed) for the statement `expr`. */
Expr* solve_restrict_formula(Expr* f, const Expr* expr, Expr* const* vars, int nv,
                             const Expr* dom);

/* `expr` && v >= 2 for every unknown (owned): what the primes allow. */
Expr* solve_restrict_prime_bounds(const Expr* expr, Expr* const* vars, int nv);

/* The parameters of `expr`, its symbols that are neither an unknown nor a
 * constant, as an owned List. */
Expr* solve_statement_parameters(const Expr* expr, Expr* const* vars, int nv);

#endif
