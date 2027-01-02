/*
 * solveint_pythag.c
 *
 * Part of the Solve[..., Integers] engine; split out of solveint.c.
 * See solveint_internal.h for the shared SICtx/SearchState substrate.
 *
 * General ("extended") Pythagorean equation
 *
 *     x_1^2 + x_2^2 + ... + x_k^2 == y^2      (k >= 3 summands, so n >= 4 vars)
 *
 * over an unbounded domain.
 *
 * k == 3: the quaternion families (py_three), complete.  k >= 4: the root with
 * the condition that it is an integer (py_root).
 *
 * The k <= 2 cases are the binary / ternary quadratic and are handled by their
 * dedicated solvers (si_solve_pell_parametric, si_solve_ternary_quadratic and
 * the general ternary solver); this path requires k >= 3.  Weighted coefficients
 * (a_i != a_j on the summands) decline -- a documented follow-up.
 */
#include "solveint.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <gmp.h>

#include "eval.h"
#include "expr.h"
#include "poly/mpoly.h"
#include "solveint_internal.h"


/* C[i]. */
static Expr* py_Ck(int i) { return mk_fn1("C", mk_int(i)); }
/* C[i]^2. */


/* Detect the homogeneous  Sum_{i} x_i^2 == y^2  shape (after dividing content):
 * every term is a pure square of a single variable, exactly one variable has a
 * coefficient of the opposite sign to the others, and ALL coefficients have equal
 * magnitude.  On success fills summ[0..k-1] (ascending summand indices), *k, and
 * *hyp (the odd-sign variable).  Returns false on any cross / linear / constant
 * term, unequal magnitudes, or fewer than 3 summands. */
static bool py_detect(const MPoly* eq, int n, int* summ, int* k, int* hyp) {
    /* coefficient of x_v^2 for each variable (0 if absent). */
    mpz_t coef[SI_MAX_VARS]; bool present[SI_MAX_VARS];
    for (int v = 0; v < n; v++) { mpz_init_set_ui(coef[v], 0); present[v] = false; }
    bool ok = true;
    for (size_t t = 0; t < eq->n_terms && ok; t++) {
        const int* ex = eq->exps + t * (size_t)n;
        int sqv = -1, others = 0;
        for (int v = 0; v < n; v++) {
            if (ex[v] == 0) continue;
            if (ex[v] == 2 && sqv < 0) sqv = v; else others++;
        }
        if (sqv < 0 || others != 0) { ok = false; break; }   /* cross/linear/const/quartic */
        mpz_set(coef[sqv], eq->coefs[t]); present[sqv] = true;
    }

    int hyp_idx = -1, k_summ = 0;
    mpz_t mag; mpz_init(mag); bool have_mag = false;
    if (ok) {
        /* All present coefficients must share |coef|; exactly one differs in sign. */
        int npos = 0, nneg = 0;
        for (int v = 0; v < n && ok; v++) {
            if (!present[v]) continue;
            mpz_t a; mpz_init(a); mpz_abs(a, coef[v]);
            if (!have_mag) { mpz_set(mag, a); have_mag = true; }
            else if (mpz_cmp(mag, a) != 0) ok = false;
            mpz_clear(a);
            if (mpz_sgn(coef[v]) > 0) npos++; else nneg++;
        }
        /* The odd one out (opposite sign) is the hypotenuse; the rest are summands.
         * Whichever sign is in the minority (and unique) is the hypotenuse. */
        if (ok) {
            int hyp_sign;
            if (npos == 1 && nneg >= 3) hyp_sign = 1;
            else if (nneg == 1 && npos >= 3) hyp_sign = -1;
            else ok = false;
            if (ok) {
                for (int v = 0; v < n; v++) {
                    if (!present[v]) continue;
                    if (mpz_sgn(coef[v]) == hyp_sign) hyp_idx = v;
                    else summ[k_summ++] = v;                  /* ascending by construction */
                }
            }
        }
    }
    mpz_clear(mag);
    for (int v = 0; v < n; v++) mpz_clear(coef[v]);
    if (!ok || hyp_idx < 0 || k_summ < 3) return false;
    *k = k_summ; *hyp = hyp_idx;
    return true;
}


/* C[5] (sum of `sign` C[i] C[j]), the terms given as {sign, i, j}. */
static Expr* py_form(const int (*t)[3], int nt) {
    Expr* sum[4];
    for (int i = 0; i < nt; i++)
        sum[i] = expr_new_function(mk_sym("Times"),
            (Expr*[]){ mk_int(t[i][0]), py_Ck(t[i][1]), py_Ck(t[i][2]) }, 3);
    return mk_fn2("Times", py_Ck(5), expr_new_function(mk_sym("Plus"), sum, (size_t)nt));
}

/* Three squares: a primitive solution has exactly one odd summand, and with
 * that one first it is  (m^2+n^2-p^2-q^2, 2(m q+n p), 2(n q-m p)),
 * m^2+n^2+p^2+q^2  for integers m, n, p, q (the norm of a quaternion times a
 * conjugate unit).  So the three positions of the odd summand, with a common
 * factor C[5], give every integer solution. */
static Expr* py_three(SICtx* c, const int* summ, int hyp) {
    static const int odd[4][3] = { {1,1,1}, {1,2,2}, {-1,3,3}, {-1,4,4} };
    static const int ev1[2][3] = { {2,1,4}, {2,2,3} };
    static const int ev2[2][3] = { {2,2,4}, {-2,1,3} };
    static const int nrm[4][3] = { {1,1,1}, {1,2,2}, {1,3,3}, {1,4,4} };
    Expr* rows[3];
    for (int o = 0; o < 3; o++) {
        Expr* val[SI_MAX_VARS] = { NULL };
        val[summ[o]] = py_form(odd, 4);
        val[summ[(o + 1) % 3]] = py_form(ev1, 2);
        val[summ[(o + 2) % 3]] = py_form(ev2, 2);
        val[hyp] = py_form(nrm, 4);
        Expr* rules[SI_MAX_VARS];
        size_t nr = 0;
        for (int v = 0; v < c->n; v++)
            if (val[v]) rules[nr++] = mk_rule(expr_copy(c->var[v]), val[v]);
        rows[o] = mk_list(rules, nr);
    }
    return eval_and_free(mk_list(rows, 3));
}

/* Four or more squares: no finite set of polynomial families is known to us, and
 * one stereographic family misses solutions (1 + 1 + 1 + 1 == 4), so the answer
 * is the root with the condition that it is an integer. */
static Expr* py_root(SICtx* c, const int* summ, int k, int hyp) {
    Expr* rows[2];
    for (int i = 0; i < 2; i++) {
        Expr* sq[SI_MAX_VARS];
        Expr* in[SI_MAX_VARS];
        for (int j = 0; j < k; j++) {
            sq[j] = mk_fn2("Power", expr_copy(c->var[summ[j]]), mk_int(2));
            in[j] = expr_copy(c->var[summ[j]]);
        }
        Expr* root = mk_fn1("Sqrt", expr_new_function(mk_sym("Plus"), sq, (size_t)k));
        in[k] = expr_copy(root);
        Expr* cond = mk_fn2("Element", expr_new_function(mk_sym("Alternatives"), in, (size_t)k + 1),
                            mk_sym("Integers"));
        Expr* rule = mk_rule(expr_copy(c->var[hyp]),
            mk_fn2("ConditionalExpression", mk_fn2("Times", mk_int(i ? 1 : -1), root), cond));
        rows[i] = mk_list(&rule, 1);
    }
    return eval_and_free(mk_list(rows, 2));
}

/* General Pythagorean solver.  Returns the owned solution List, or NULL
 * to decline (not this shape, bounded / constrained, or k < 3). */
Expr* si_solve_general_pythagorean(SICtx* c) {
    if (c->neq != 1 || c->n < 4) return NULL;
    /* Fully unbounded and unconstrained only: a bounded / ordered instance is left
     * to the finite leaf search, which already enumerates it. */
    for (int i = 0; i < c->n; i++) if (c->has_lo[i] || c->has_hi[i]) return NULL;
    if (c->n_ord != 0 || c->n_neq != 0 || c->n_abs_ord != 0 || !c->all_captured)
        return NULL;

    int summ[SI_MAX_VARS], k = 0, hyp = -1;
    if (!py_detect(c->eq[0], c->n, summ, &k, &hyp)) return NULL;

    return k == 3 ? py_three(c, summ, hyp) : py_root(c, summ, k, hyp);
}
