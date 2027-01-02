/*
 * solvemod.c
 *
 * Modular solving pre-pass for Solve[poly == 0, x, Modulus -> p].
 * See solvemod.h for the contract and the refusal policy.
 */

#include "solvemod.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#include "eval.h"
#include "expr.h"
#include "gbmod.h"
#include "groebner.h"
#include "internal.h"
#include "poly.h"
#include "solvemod_roots.h"
#include "sym_names.h"
#include "symtab.h"

/* ------------------------------------------------------------------ *
 *  Tiny construction helpers (mirror the sibling solve specialists). *
 * ------------------------------------------------------------------ */

static Expr* mk_int(int64_t v) { return expr_new_integer(v); }
static Expr* mk_sym(const char* s) { return expr_new_symbol(s); }
static Expr* mk_fn2(const char* head, Expr* a, Expr* b) {
    return expr_new_function(mk_sym(head), (Expr*[]){ a, b }, 2);
}
static Expr* mk_rule(Expr* lhs, Expr* rhs) { return mk_fn2("Rule", lhs, rhs); }
static Expr* mk_list(Expr** args, size_t n) {
    return expr_new_function(mk_sym("List"), args, n);
}

/* Is `modulus` an integer >= 2? */
static bool usable_modulus(const Expr* m) {
    if (!m) return false;
    if (m->type == EXPR_INTEGER) return m->data.integer >= 2;
    return m->type == EXPR_BIGINT && mpz_sgn(m->data.bigint) > 0;
}

/* Resolve the single solve variable.  `vars` is the symbol-only spec:
 * a bare symbol, or a List of exactly one symbol.  Returns the symbol
 * (borrowed) or NULL to refuse (system / multivariable / malformed). */
static Expr* single_var(Expr* vars) {
    if (!vars) return NULL;
    if (vars->type == EXPR_SYMBOL) return vars;
    if (vars->type == EXPR_FUNCTION
        && vars->data.function.head->type == EXPR_SYMBOL
        && vars->data.function.head->data.symbol.name == SYM_List
        && vars->data.function.arg_count == 1
        && vars->data.function.args[0]->type == EXPR_SYMBOL) {
        return vars->data.function.args[0];
    }
    return NULL;
}

static bool is_int(const Expr* e, int64_t v) {
    return e && e->type == EXPR_INTEGER && e->data.integer == v;
}

/* GCD[e, n] == 1: is the integer e a unit mod n? */
static bool is_unit(const Expr* e, const Expr* n) {
    Expr* g = eval_and_free(mk_fn2("GCD", expr_copy((Expr*)e), expr_copy((Expr*)n)));
    bool one = is_int(g, 1);
    expr_free(g);
    return one;
}

/* lhs - rhs over one denominator: *num / *den (owned). */
static void mod_split_fraction(const Expr* residual, Expr** num, Expr** den) {
    Expr* tog = eval_and_free(expr_new_function(mk_sym("Together"),
                                                (Expr*[]){ expr_copy((Expr*)residual) }, 1));
    *den = eval_and_free(expr_new_function(mk_sym("Denominator"), (Expr*[]){ expr_copy(tog) }, 1));
    *num = eval_and_free(expr_new_function(mk_sym("Numerator"), (Expr*[]){ tog }, 1));
}

/* The numerator of `residual` (borrowed) when its denominator is an integer
 * that is a unit mod n, so that the residual vanishes mod n exactly where
 * the numerator does: x - 1/2 mod 5 is 2 x - 1 (x == 3).  NULL when the
 * denominator has a prime factor of n (1/5 is not defined mod 5) or is not an
 * integer. */
static Expr* mod_clear_denominator(const Expr* residual, const Expr* n) {
    Expr *num, *den;
    mod_split_fraction(residual, &num, &den);
    if (!expr_is_integer_like(den) || !is_unit(den, n)) { expr_free(num); num = NULL; }
    expr_free(den);
    return num;
}

/* The integer coefficients of the polynomial `e` in `var`, lowest first, in a
 * malloc'ed array; NULL when it is none (a free parameter). */
static mpz_t* integer_coefficients(const Expr* e, const Expr* var, size_t* len) {
    Expr* l = eval_and_free(mk_fn2("CoefficientList", expr_copy((Expr*)e), expr_copy((Expr*)var)));
    mpz_t* c = NULL;
    *len = 0;
    if (l->type == EXPR_FUNCTION && l->data.function.head->type == EXPR_SYMBOL
        && l->data.function.head->data.symbol.name == SYM_List) {
        size_t n = l->data.function.arg_count;
        bool ok = true;
        for (size_t i = 0; i < n && ok; i++) ok = expr_is_integer_like(l->data.function.args[i]);
        if (ok) {
            c = (mpz_t*)malloc((n ? n : 1) * sizeof(mpz_t));
            for (size_t i = 0; i < n; i++) {
                mpz_init(c[i]);
                expr_to_mpz(l->data.function.args[i], c[i]);
            }
            *len = n;
        }
    }
    expr_free(l);
    return c;
}

static void free_coefficients(mpz_t* c, size_t len) {
    for (size_t i = 0; i < len; i++) mpz_clear(c[i]);
    free(c);
}

/* ------------------------------------------------------------------ *
 *  Systems.  Modulo a prime p: a lexicographic Groebner basis over     *
 *  GF(p) (gbmod.c) and back-substitution.  Modulo p^k: each solution   *
 *  mod p^j is extended to p^(j+1) by trying its p^nvar lifts.  Modulo  *
 *  n: the Chinese remainder theorem over the prime powers of n.        *
 * ------------------------------------------------------------------ */

/* Residue tuples, nvar values each. */
typedef struct { uint64_t* v; size_t n, cap; int nvar; } ModTuples;

static void tuples_push(ModTuples* t, const uint64_t* vals) {
    if (t->n == t->cap) {
        t->cap = t->cap ? 2 * t->cap : 16;
        t->v = (uint64_t*)realloc(t->v, t->cap * (size_t)t->nvar * sizeof(uint64_t));
    }
    for (int i = 0; i < t->nvar; i++) t->v[t->n * (size_t)t->nvar + (size_t)i] = vals[i];
    t->n++;
}

typedef struct {
    GFpPoly** gb; int ngb;
    int       nvar;
    uint64_t  p;
    ModTuples sols;
    bool      overflow;
} ModSysCtx;

/* Substitute the already-assigned higher variables (indices > vi) into g. */
static GFpPoly* modsys_subst_higher(const GFpPoly* g, const uint64_t* values,
                                    int vi, int nvar) {
    GFpPoly* cur = gfp_poly_copy(g);
    for (int idx = vi + 1; idx < nvar; idx++) {
        GFpPoly* nx = gfp_poly_subst(cur, idx, values[idx]);
        gfp_poly_free(cur);
        cur = nx;
    }
    return cur;
}

/* The roots mod p of g, univariate in variable vi and not zero. */
static bool modsys_roots(const GFpPoly* g, int vi, mpz_t** roots, size_t* nr) {
    size_t len = (size_t)gfp_degree_in(g, vi) + 1;
    mpz_t* c = (mpz_t*)malloc(len * sizeof(mpz_t));
    for (size_t i = 0; i < len; i++) mpz_init(c[i]);
    for (size_t t = 0; t < g->n_terms; t++) {
        int e = g->exps[t * (size_t)g->n_vars + (size_t)vi];
        mpz_add_ui(c[e], c[e], (unsigned long)g->coefs[t]);
    }
    mpz_t p;
    mpz_init_set_ui(p, (unsigned long)g->p);
    bool ok = solvemod_roots(c, len, p, roots, nr);
    mpz_clear(p);
    free_coefficients(c, len);
    return ok;
}

/* Triangular back-substitution over GF(p): solve the last variable first
 * (its lex GB generator is univariate), branch over each residue root, and
 * recurse.  A variable with no univariate generator at its level is free and
 * ranges over all of GF(p); the leaf verifies every generator vanishes. */
static void modsys_rec(ModSysCtx* c, uint64_t* values, int depth) {
    if (c->overflow) return;
    if (c->sols.n > SOLVEMOD_MAX_SOLS) { c->overflow = true; return; }
    if (depth == c->nvar) {
        for (int g = 0; g < c->ngb; g++)
            if (gfp_eval_full(c->gb[g], values) != 0) return;
        tuples_push(&c->sols, values);
        return;
    }
    int vi = c->nvar - 1 - depth;
    GFpPoly* best = NULL; int bestdeg = 0;
    for (int g = 0; g < c->ngb; g++) {
        GFpPoly* s = modsys_subst_higher(c->gb[g], values, vi, c->nvar);
        if (gfp_univariate_in(s, vi) && gfp_degree_in(s, vi) >= 1) {
            int dg = gfp_degree_in(s, vi);
            if (!best || dg < bestdeg) { if (best) gfp_poly_free(best); best = s; bestdeg = dg; continue; }
        }
        gfp_poly_free(s);
    }
    if (best) {
        mpz_t* roots = NULL;
        size_t nr = 0;
        if (!modsys_roots(best, vi, &roots, &nr)) c->overflow = true;
        gfp_poly_free(best);
        for (size_t i = 0; i < nr && !c->overflow; i++) {
            values[vi] = (uint64_t)mpz_get_ui(roots[i]);
            modsys_rec(c, values, depth + 1);
        }
        solvemod_roots_free(roots, nr);
    } else if (c->p > SOLVEMOD_MAX_SOLS) {
        c->overflow = true;
    } else {
        for (uint64_t r = 0; r < c->p && !c->overflow; r++) {   /* free variable */
            values[vi] = r;
            modsys_rec(c, values, depth + 1);
        }
    }
}

/* The solutions mod the prime p of the system eq[] (integer coefficients). */
static bool modsys_prime(GBPoly* const* eq, int m, int nvar, uint64_t p, ModTuples* out) {
    GFpPoly** F = (GFpPoly**)malloc(sizeof(GFpPoly*) * (size_t)(m > 0 ? m : 1));
    int nF = 0;
    for (int i = 0; i < m; i++) {
        GFpPoly* gp = gfp_from_gbpoly(eq[i], GB_ORDER_LEX, p);
        if (gp && !gfp_poly_is_zero(gp)) F[nF++] = gp;
        else if (gp) gfp_poly_free(gp);
    }
    size_t nG = 0;
    GFpPoly** G = nF ? gfp_buchberger(F, (size_t)nF, &nG) : NULL;
    for (int i = 0; i < nF; i++) gfp_poly_free(F[i]);
    free(F);
    ModSysCtx c;
    c.gb = G; c.ngb = (int)nG; c.nvar = nvar; c.p = p; c.overflow = false;
    c.sols = (ModTuples){ NULL, 0, 0, nvar };
    bool unit = false;          /* a non-zero constant generator: no solution */
    for (size_t i = 0; i < nG && !unit; i++)
        unit = gfp_poly_is_constant(G[i]) && !gfp_poly_is_zero(G[i]);
    if (!unit) {
        uint64_t* values = (uint64_t*)calloc((size_t)nvar, sizeof(uint64_t));
        modsys_rec(&c, values, 0);
        free(values);
    }
    if (G) gfp_basis_free(G, nG);
    if (c.overflow) { free(c.sols.v); return false; }
    *out = c.sols;
    return true;
}

/* The solutions mod q p among the p^nvar lifts of each solution mod q. */
static bool modsys_lift(GBPoly* const* eq, int m, uint64_t q, uint64_t p, ModTuples* t) {
    int nv = t->nvar;
    double lifts = 1.0;
    for (int i = 0; i < nv; i++) lifts *= (double)p;
    if (lifts * (double)t->n > 1e7) return false;
    GFpPoly** F = (GFpPoly**)malloc(sizeof(GFpPoly*) * (size_t)(m > 0 ? m : 1));
    for (int i = 0; i < m; i++) F[i] = gfp_from_gbpoly(eq[i], GB_ORDER_LEX, q * p);
    ModTuples out = { NULL, 0, 0, nv };
    uint64_t* d = (uint64_t*)calloc((size_t)nv, sizeof(uint64_t));
    uint64_t* x = (uint64_t*)malloc((size_t)nv * sizeof(uint64_t));
    for (size_t s = 0; s < t->n && out.n <= SOLVEMOD_MAX_SOLS; s++) {
        for (bool more = true; more;) {
            for (int i = 0; i < nv; i++) x[i] = t->v[s * (size_t)nv + (size_t)i] + q * d[i];
            bool zero = true;
            for (int i = 0; i < m && zero; i++) zero = gfp_eval_full(F[i], x) == 0;
            if (zero) tuples_push(&out, x);
            more = false;                                   /* odometer */
            for (int i = 0; i < nv && !more; i++) {
                if (++d[i] < p) more = true;
                else d[i] = 0;
            }
        }
    }
    free(d); free(x);
    for (int i = 0; i < m; i++) gfp_poly_free(F[i]);
    free(F);
    free(t->v);
    *t = out;
    return out.n <= SOLVEMOD_MAX_SOLS;
}

/* Combine solutions a mod A and b mod B, gcd(A, B) == 1, into a (mod A B). */
static bool modsys_crt(ModTuples* a, uint64_t A, const ModTuples* b, uint64_t B) {
    if ((double)a->n * (double)b->n > (double)SOLVEMOD_MAX_SOLS) return false;
    mpz_t ma, mb;
    mpz_init_set_ui(ma, (unsigned long)A);
    mpz_init_set_ui(mb, (unsigned long)B);
    mpz_invert(ma, ma, mb);
    uint64_t inv = (uint64_t)mpz_get_ui(ma);                /* A^-1 mod B */
    mpz_clear(ma);
    mpz_clear(mb);
    int nv = a->nvar;
    ModTuples out = { NULL, 0, 0, nv };
    uint64_t* x = (uint64_t*)malloc((size_t)nv * sizeof(uint64_t));
    for (size_t i = 0; i < a->n; i++)
        for (size_t j = 0; j < b->n; j++) {
            for (int k = 0; k < nv; k++) {
                uint64_t u = a->v[i * (size_t)nv + (size_t)k], w = b->v[j * (size_t)nv + (size_t)k];
                x[k] = u + A * ((w + B - u % B) % B * inv % B);
            }
            tuples_push(&out, x);
        }
    free(x);
    free(a->v);
    *a = out;
    return true;
}

static int g_sort_nvar;     /* tuple length for the comparison below */
static int tuple_cmp(const void* a, const void* b) {
    const uint64_t *x = (const uint64_t*)a, *y = (const uint64_t*)b;
    for (int i = 0; i < g_sort_nvar; i++)
        if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
    return 0;
}

/* Solve a polynomial system mod n < 2^31.  `equations` is List/And of Equal
 * (or a single Equal); `vars` is a List of >= 1 distinct symbols.  Returns
 * {{v -> r, ...}, ...} (r in [0, n)) in ascending order, {} if inconsistent,
 * or NULL to refuse (non-polynomial, a free parameter, a denominator that is
 * no unit, too many solutions). */
static Expr* solvemod_solve_system(Expr* equations, Expr* vars, const Expr* modulus) {
    if (modulus->type != EXPR_INTEGER || modulus->data.integer >= INT64_C(2147483648)) return NULL;
    uint64_t n = (uint64_t)modulus->data.integer;
    if (!vars || vars->type != EXPR_FUNCTION
        || vars->data.function.head->type != EXPR_SYMBOL
        || vars->data.function.head->data.symbol.name != SYM_List) return NULL;
    int nv = (int)vars->data.function.arg_count;
    if (nv < 1) return NULL;
    Expr** var_arr = vars->data.function.args;
    for (int j = 0; j < nv; j++) {
        if (var_arr[j]->type != EXPR_SYMBOL) return NULL;
        for (int k = 0; k < j; k++)
            if (var_arr[j]->data.symbol.name == var_arr[k]->data.symbol.name) return NULL;
    }

    Expr* one[1] = { equations };
    Expr** eq_arr = one;
    int m = 1;
    const char* h = equations->type == EXPR_FUNCTION && equations->data.function.head->type == EXPR_SYMBOL
                  ? equations->data.function.head->data.symbol.name : NULL;
    if (h == SYM_List || h == SYM_And) {
        eq_arr = equations->data.function.args;
        m = (int)equations->data.function.arg_count;
    }
    GBPoly** eq = (GBPoly**)malloc(sizeof(GBPoly*) * (size_t)(m > 0 ? m : 1));
    int ne = 0;
    bool ok = true;
    for (int i = 0; i < m && ok; i++) {
        Expr* e = eq_arr[i];
        ok = e->type == EXPR_FUNCTION && e->data.function.head->type == EXPR_SYMBOL
          && e->data.function.head->data.symbol.name == SYM_Equal && e->data.function.arg_count == 2;
        if (!ok) break;
        Expr* diff = eval_and_free(mk_fn2("Plus", expr_copy(e->data.function.args[0]),
                            mk_fn2("Times", mk_int(-1), expr_copy(e->data.function.args[1]))));
        Expr* num = mod_clear_denominator(diff, modulus);
        expr_free(diff);
        if (num) num = eval_and_free(internal_expand(&num, 1));
        GBPoly* g = num ? gb_from_expr(num, var_arr, nv, GB_ORDER_LEX, 0, NULL) : NULL;
        if (num) expr_free(num);
        if (g) eq[ne++] = g; else ok = false;
    }

    /* prime power by prime power (trial division: n < 2^31) */
    ModTuples all = { NULL, 0, 0, nv };
    uint64_t done = 1, rest = n;
    for (uint64_t p = 2; ok && rest > 1; p++) {
        if (p * p > rest) p = rest;
        if (rest % p != 0) continue;
        ModTuples t = { NULL, 0, 0, nv };
        ok = modsys_prime(eq, ne, nv, p, &t);
        uint64_t q = p;
        for (rest /= p; rest % p == 0; rest /= p, q *= p)
            if (ok) ok = modsys_lift(eq, ne, q, p, &t);
        if (ok && done > 1) ok = modsys_crt(&all, done, &t, q);
        else if (ok) { all = t; t.v = NULL; }
        free(t.v);
        done *= q;
    }
    for (int i = 0; i < ne; i++) gb_poly_free(eq[i]);
    free(eq);
    if (!ok) { free(all.v); return NULL; }

    g_sort_nvar = nv;
    if (all.n > 1) qsort(all.v, all.n, (size_t)nv * sizeof(uint64_t), tuple_cmp);
    Expr** rows = (Expr**)malloc(sizeof(Expr*) * (all.n ? all.n : 1));
    Expr** rules = (Expr**)malloc(sizeof(Expr*) * (size_t)nv);
    for (size_t i = 0; i < all.n; i++) {
        for (int j = 0; j < nv; j++)
            rules[j] = mk_rule(expr_copy(var_arr[j]),
                               mk_int((int64_t)all.v[i * (size_t)nv + (size_t)j]));
        rows[i] = mk_list(rules, (size_t)nv);
    }
    Expr* result = mk_list(rows, all.n);
    free(rules);
    free(rows);
    free(all.v);
    return result;
}

/* ------------------------------------------------------------------ *
 *  Inequations beside the equations: Solve[{x^2 == 1, x != 1}, x,     *
 *  Modulus -> 5].  Over Z/pZ every solution is a tuple of residues,   *
 *  so whether u - v vanishes there is decided exactly by Mod.         *
 * ------------------------------------------------------------------ */

static bool is_head_sym(const Expr* e, const char* name) {
    return e && e->type == EXPR_FUNCTION
        && e->data.function.head->type == EXPR_SYMBOL
        && e->data.function.head->data.symbol.name == name;
}

/* Gather the atoms of a List / And of relations: equations into eqs[],
 * inequations (an Unequal of k >= 2 arguments means pairwise distinct) into
 * nes[] as residual pairs.  Borrowed pointers for eqs; nes holds owned
 * Unequal[u, v].  False on any other conjunct. */
static bool modineq_split(Expr* e, Expr*** eqs, int* neq, Expr*** nes, int* nne, int* cap) {
    if (is_head_sym(e, SYM_And) || is_head_sym(e, SYM_List)) {
        for (size_t i = 0; i < e->data.function.arg_count; i++)
            if (!modineq_split(e->data.function.args[i], eqs, neq, nes, nne, cap)) return false;
        return true;
    }
    if (!e || e->type != EXPR_FUNCTION) return false;
    if (*neq + *nne + (int)e->data.function.arg_count * (int)e->data.function.arg_count >= *cap) {
        *cap = 2 * (*cap + (int)e->data.function.arg_count * (int)e->data.function.arg_count) + 8;
        *eqs = (Expr**)realloc(*eqs, sizeof(Expr*) * (size_t)*cap);
        *nes = (Expr**)realloc(*nes, sizeof(Expr*) * (size_t)*cap);
    }
    if (is_head_sym(e, SYM_Equal) && e->data.function.arg_count == 2) {
        (*eqs)[(*neq)++] = e;
        return true;
    }
    if (is_head_sym(e, SYM_Unequal) && e->data.function.arg_count >= 2) {
        size_t n = e->data.function.arg_count;
        for (size_t i = 0; i < n; i++)
            for (size_t j = i + 1; j < n; j++)
                (*nes)[(*nne)++] = mk_fn2("Unequal", expr_copy(e->data.function.args[i]),
                                          expr_copy(e->data.function.args[j]));
        return true;
    }
    return false;
}

/* The relation rel (Equal or Unequal) at the residue assignment `rules`:
 * 1 holds, 0 fails, -1 undecided (a denominator that vanishes mod p, or a
 * residual that is not a residue). */
static int modineq_holds(const Expr* rel, Expr* rules, const Expr* p) {
    Expr* diff = mk_fn2("Plus", expr_copy(rel->data.function.args[0]),
                        mk_fn2("Times", mk_int(-1), expr_copy(rel->data.function.args[1])));
    Expr* sub = eval_and_free(internal_replace_all((Expr*[]){ eval_and_free(diff), expr_copy(rules) }, 2));
    Expr* num = mod_clear_denominator(sub, p);
    expr_free(sub);
    if (!num) return -1;
    Expr* m = eval_and_free(internal_mod((Expr*[]){ num, expr_copy((Expr*)p) }, 2));
    int r = -1;
    if (m && expr_is_integer_like(m)) {
        bool zero = is_int(m, 0);
        r = is_head_sym(rel, SYM_Equal) ? zero : !zero;
    }
    if (m) expr_free(m);
    return r;
}

/* Every residue tuple of the variables, in ascending order, as rule lists;
 * NULL past the cap. */
static Expr* modineq_all_points(Expr** var_arr, int n, const Expr* modulus) {
    if (modulus->type != EXPR_INTEGER) return NULL;
    int64_t p = modulus->data.integer;
    double total = 1.0;
    for (int i = 0; i < n; i++) total *= (double)p;
    if (total > (double)SOLVEMOD_MAX_SOLS) return NULL;
    size_t N = (size_t)total;
    Expr** sols = (Expr**)malloc(sizeof(Expr*) * (N ? N : 1));
    int64_t* val = (int64_t*)calloc((size_t)n, sizeof(int64_t));
    for (size_t k = 0; k < N; k++) {
        Expr** rules = (Expr**)malloc(sizeof(Expr*) * (size_t)n);
        for (int i = 0; i < n; i++) rules[i] = mk_rule(expr_copy(var_arr[i]), mk_int(val[i]));
        sols[k] = mk_list(rules, (size_t)n);
        free(rules);
        for (int i = n - 1; i >= 0; i--) {            /* odometer, last fastest */
            if (++val[i] < p) break;
            val[i] = 0;
        }
    }
    free(val);
    Expr* out = mk_list(sols, N);
    free(sols);
    return out;
}

/* Solve a conjunction of equations and inequations over Z/pZ: the equations
 * alone (every residue tuple when there are none), then the solutions where
 * every inequation holds.  NULL to refuse. */
static Expr* solvemod_with_inequations(Expr** eqs, int neq, Expr** nes, int nne,
                                       Expr* vars, Expr* dom, Expr* modulus) {
    Expr** var_arr; int n;
    Expr* one[1];
    if (vars->type == EXPR_SYMBOL) { one[0] = vars; var_arr = one; n = 1; }
    else if (is_head_sym(vars, SYM_List) && vars->data.function.arg_count >= 1) {
        var_arr = vars->data.function.args;
        n = (int)vars->data.function.arg_count;
    } else return NULL;
    for (int i = 0; i < n; i++) if (var_arr[i]->type != EXPR_SYMBOL) return NULL;

    /* One variable: the first equation alone, the others tested below. */
    Expr* base = NULL;
    if (neq > 0) {
        Expr* sys = NULL;
        if (neq == 1 || n == 1) sys = expr_copy(eqs[0]);
        else {
            Expr** cp = (Expr**)malloc(sizeof(Expr*) * (size_t)neq);
            for (int i = 0; i < neq; i++) cp[i] = expr_copy(eqs[i]);
            sys = expr_new_function(mk_sym("List"), cp, (size_t)neq);
            free(cp);
        }
        base = solvemod_solve_modular(sys, vars, dom, modulus);
        expr_free(sys);
        if (!base) return NULL;
        /* {{}}: every residue solves it */
        if (is_head_sym(base, SYM_List) && base->data.function.arg_count == 1
            && is_head_sym(base->data.function.args[0], SYM_List)
            && base->data.function.args[0]->data.function.arg_count == 0) {
            expr_free(base);
            base = NULL;
        }
    }
    if (!base) base = modineq_all_points(var_arr, n, modulus);
    if (!base || !is_head_sym(base, SYM_List)) { if (base) expr_free(base); return NULL; }

    size_t nb = base->data.function.arg_count, k = 0;
    Expr** keep = (Expr**)malloc(sizeof(Expr*) * (nb ? nb : 1));
    bool ok = true;
    for (size_t i = 0; i < nb && ok; i++) {
        Expr* rules = base->data.function.args[i];
        /* each solution must assign every variable (the system path does) */
        if (!is_head_sym(rules, SYM_List) || (int)rules->data.function.arg_count != n) {
            ok = false;
            break;
        }
        bool hold = true;
        for (int j = 1; j < neq && hold && ok && n == 1; j++) {
            int h = modineq_holds(eqs[j], rules, modulus);
            if (h < 0) ok = false; else hold = h == 1;
        }
        for (int j = 0; j < nne && hold && ok; j++) {
            int h = modineq_holds(nes[j], rules, modulus);
            if (h < 0) ok = false; else hold = h == 1;
        }
        if (ok && hold) keep[k++] = expr_copy(rules);
    }
    expr_free(base);
    if (!ok) {
        for (size_t i = 0; i < k; i++) expr_free(keep[i]);
        free(keep);
        return NULL;
    }
    Expr* out = mk_list(keep, k);
    free(keep);
    return out;
}

Expr* solvemod_solve_modular(Expr* equation, Expr* vars, Expr* dom,
                             Expr* modulus) {
    (void)dom;  /* Modulus overrides any domain. */
    if (!equation || !vars) return NULL;

    if (!usable_modulus(modulus)) return NULL;

    /* An inequation among the conjuncts (or a conjunction in one variable):
     * the equations solved alone, then filtered exactly. */
    if (is_head_sym(equation, SYM_Unequal)
        || ((is_head_sym(equation, SYM_And) || is_head_sym(equation, SYM_List))
            && equation->data.function.arg_count >= 1)) {
        Expr** eqs = NULL; Expr** nes = NULL;
        int neq = 0, nne = 0, cap = 0;
        Expr* out = NULL;
        bool split = modineq_split(equation, &eqs, &neq, &nes, &nne, &cap);
        if (split && (nne > 0 || single_var(vars)))
            out = solvemod_with_inequations(eqs, neq, nes, nne, vars, dom, modulus);
        for (int i = 0; i < nne; i++) expr_free(nes[i]);
        free(eqs);
        free(nes);
        if (split && (nne > 0 || single_var(vars))) return out;
    }

    Expr* var = single_var(vars);
    if (!var) return solvemod_solve_system(equation, vars, modulus);

    /* Require an explicit equation lhs == rhs. */
    if (equation->type != EXPR_FUNCTION
        || equation->data.function.head->type != EXPR_SYMBOL
        || equation->data.function.head->data.symbol.name != SYM_Equal
        || equation->data.function.arg_count != 2) {
        return NULL;
    }
    Expr* lhs = equation->data.function.args[0];
    Expr* rhs = equation->data.function.args[1];

    /* residual = lhs - rhs. */
    Expr* residual = eval_and_free(mk_fn2("Plus",
        expr_copy(lhs),
        mk_fn2("Times", mk_int(-1), expr_copy(rhs))));

    /* num/den vanishes mod n where num does and den is a unit: 1/x == 3 mod 7
     * is 1 - 3 x == 0.  A constant denominator that is no unit (x/2 mod 4)
     * leaves the equation undefined, and Solve unevaluated. */
    Expr *num, *den, *out = NULL;
    mod_split_fraction(residual, &num, &den);
    expr_free(residual);
    mpz_t *cn = NULL, *cd = NULL;
    size_t ln = 0, ld = 0;
    if (is_polynomial(num, &var, 1) && is_polynomial(den, &var, 1)) {
        cn = integer_coefficients(num, var, &ln);
        cd = integer_coefficients(den, var, &ld);
    }
    expr_free(num);
    expr_free(den);
    mpz_t n, v, g;
    mpz_init(n); mpz_init(v); mpz_init(g);
    expr_to_mpz(modulus, n);
    if (cn && cd) {
        mpz_gcd(g, ld ? cd[0] : n, n);
        bool zero = true;
        for (size_t i = 0; i < ln && zero; i++) zero = mpz_divisible_p(cn[i], n) != 0;
        mpz_t* roots = NULL;
        size_t nr = 0;
        if (ld <= 1 && mpz_cmp_ui(g, 1) != 0) {
            /* undefined mod n */
        } else if (zero) {
            /* identically zero: every residue, {{}}, without poles */
            if (ld <= 1) {
                Expr* empty = mk_list(NULL, 0);
                out = mk_list(&empty, 1);
            }
        } else if (solvemod_roots(cn, ln, n, &roots, &nr)) {
            Expr** sols = (Expr**)malloc(sizeof(Expr*) * (nr ? nr : 1));
            size_t k = 0;
            for (size_t i = 0; i < nr; i++) {
                if (ld > 1) {
                    mpz_set_ui(v, 0);
                    for (size_t j = ld; j-- > 0;) {
                        mpz_mul(v, v, roots[i]);
                        mpz_add(v, v, cd[j]);
                        mpz_mod(v, v, n);
                    }
                    mpz_gcd(g, v, n);
                    if (mpz_cmp_ui(g, 1) != 0) continue;
                }
                Expr* rule = mk_rule(expr_copy(var),
                    expr_bigint_normalize(expr_new_bigint_from_mpz(roots[i])));
                sols[k++] = mk_list(&rule, 1);
            }
            out = mk_list(sols, k);
            free(sols);
            solvemod_roots_free(roots, nr);
        }
    }
    mpz_clear(n); mpz_clear(v); mpz_clear(g);
    if (cn) free_coefficients(cn, ln);
    if (cd) free_coefficients(cd, ld);
    return out;
}

/* ------------------------------------------------------------------ *
 *  Qualified-builtin entry: Solve`SolveModular[eqn, var, p]          *
 * ------------------------------------------------------------------ */

static Expr* builtin_solve_modular(Expr* res) {
    if (!res || res->type != EXPR_FUNCTION) return NULL;
    if (res->data.function.arg_count != 3) return NULL;
    Expr* equation = res->data.function.args[0];
    Expr* var      = res->data.function.args[1];
    Expr* modulus  = res->data.function.args[2];
    return solvemod_solve_modular(equation, var, NULL, modulus);
}

void solvemod_init(void) {
    symtab_add_builtin("Solve`SolveModular", builtin_solve_modular);
    symtab_get_def("Solve`SolveModular")->attributes |= ATTR_PROTECTED;
    symtab_set_docstring("Solve`SolveModular",
        "Solve`SolveModular[eqn, var, p]\n"
        "\tInternal: solves a single-variable polynomial equation eqn\n"
        "\tfor var over Z/pZ, returning {{var -> r}, ...} with r\n"
        "\tascending in [0, p), for any integer p >= 2.  Refuses\n"
        "\t(returns unevaluated) for residuals that are not rational\n"
        "\tfunctions with integer coefficients.");
}
