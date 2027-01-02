/*
 * reduce_kernel.h
 *
 * Reduce for one equation with parameters that is not a polynomial in the
 * variable: a Sin[x] == b, a E^(2 x) + b E^x + c == 0, Sin[a x] == 0, a^x == b.
 *
 * Solve answers such an equation for generic parameter values.  Reduce has to
 * report the special values too, and gets them from three exact steps, each a
 * disjunction that covers every parameter value:
 *
 *   product   f1 f2 ... == 0 is the union of f_i == 0, a factor free of the
 *             variable included (a (Sin[x] - 1) == 0 holds for every x at
 *             a == 0), under the condition that no factor has a pole there;
 *   kernel    P(K(x)) == 0 with P a polynomial and K one non-polynomial
 *             function: P(t) == 0 is reduced for t, with the full case tree of
 *             its coefficients, and each branch t == v gives K(x) == v;
 *   argument  h(u(x)) == v with parameters in u: h(s) == v is solved for s and
 *             each member s == w of its families gives u(x) == w, reduced
 *             again (a x == 2 Pi C[1] has the case a == 0 && C[1] == 0).
 *
 * The generic solver of h(x) == v is a callback, so that the steps end there.
 * Declines (NULL) when the equation has no parameter or another shape.
 */
#ifndef REDUCE_KERNEL_H
#define REDUCE_KERNEL_H

#include "expr.h"
#include "reduce_opts.h"

/* Solves `resid == 0` for `var` over `dom` (NULL: Complexes) as a formula. */
typedef Expr* (*ReduceBaseSolver)(const Expr* resid, const Expr* var,
                                  const Expr* dom, const ReduceOpts* opts);

Expr* reduce_kernel_equation(const Expr* resid, const Expr* var, const Expr* dom,
                             const ReduceOpts* opts, ReduceBaseSolver base);

/* The product step alone, parameters or not, for a residual with two or more
 * factors in the variable; NULL when it is none or a factor declines. */
Expr* reduce_product_equation(const Expr* resid, const Expr* var, const Expr* dom,
                              const ReduceOpts* opts);

#endif /* REDUCE_KERNEL_H */
