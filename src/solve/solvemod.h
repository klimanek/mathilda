/*
 * solvemod.h
 *
 * Modular solving pre-pass for Solve[..., Modulus -> p].
 *
 * Solve[poly == 0, x, Modulus -> p] solves a single-variable polynomial
 * equation over the finite ring Z/pZ.  This is a fundamentally different
 * value domain from the characteristic-0 dispatch (radicals, Cardano,
 * Root[] objects are all meaningless mod p), so it runs as a pre-pass in
 * builtin_solve before the ordinary specialists.
 *
 * One equation in one variable: num/den == 0 holds where the numerator
 * vanishes and the denominator is a unit; the roots come from
 * solvemod_roots.h, for any integer modulus n >= 2.  A system, n < 2^31: a
 * Groebner basis modulo each prime of n, lifting to the prime powers, and the
 * Chinese remainder theorem.  Inequations filter the residue tuples.  A
 * non-polynomial residual, a free parameter, a denominator that shares a
 * factor with n, or more than SOLVEMOD_MAX_SOLS solutions cause a REFUSAL
 * (NULL -> Solve stays unevaluated), never a silently ignored Modulus.
 */
#ifndef SOLVEMOD_H
#define SOLVEMOD_H

#include "expr.h"

/* Solve `equation` (an Equal[lhs, rhs]) for `vars` over Z/pZ where p is
 * given by the borrowed `modulus` expression (the rhs of Modulus -> p).
 * `dom` is borrowed and ignored (Modulus overrides any domain).  Returns
 * a solution List {{var -> r1}, ...} with r ascending in [0, p), or NULL
 * to refuse (leaving Solve unevaluated).  All arguments are borrowed. */
Expr* solvemod_solve_modular(Expr* equation, Expr* vars, Expr* dom,
                             Expr* modulus);

/* Registers the qualified builtin Solve`SolveModular. */
void solvemod_init(void);

#endif /* SOLVEMOD_H */
