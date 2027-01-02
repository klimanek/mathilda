/*
 * reduce_kernel.c -- see reduce_kernel.h.
 */
#include "reduce_kernel.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

#include "eval.h"
#include "expr.h"
#include "solve_canon.h"
#include "sym_intern.h"
#include "sym_names.h"

/* ------------------------------------------------------------------ *
 *  Small helpers                                                      *
 * ------------------------------------------------------------------ */

static Expr* rk_fn(const char* h, Expr** a, size_t n) {
    return expr_new_function(expr_new_symbol(h), a, n);
}
static Expr* rk_fn1(const char* h, Expr* a) { return rk_fn(h, &a, 1); }
static Expr* rk_fn2(const char* h, Expr* a, Expr* b) {
    return rk_fn(h, (Expr*[]){ a, b }, 2);
}
static bool rk_is(const Expr* e, const char* h) {
    return e && e->type == EXPR_FUNCTION && e->data.function.head->type == EXPR_SYMBOL
        && e->data.function.head->data.symbol.name == h;
}
static bool rk_sym(const Expr* e, const char* s) {
    return e && e->type == EXPR_SYMBOL && e->data.symbol.name == s;
}
static bool rk_numeric(const Expr* e) {
    Expr* q = eval_and_free(rk_fn1(SYM_NumericQ, expr_copy((Expr*)e)));
    bool yes = rk_sym(q, SYM_True);
    expr_free(q);
    return yes;
}

static bool rk_contains(const Expr* e, const Expr* var) {
    if (expr_eq(e, var)) return true;
    if (e->type != EXPR_FUNCTION) return false;
    if (rk_contains(e->data.function.head, var)) return true;
    for (size_t i = 0; i < e->data.function.arg_count; i++)
        if (rk_contains(e->data.function.args[i], var)) return true;
    return false;
}

/* Does `e` have a part free of `var` that is not a number: a parameter, or a
 * generated constant such as C[1]? */
static bool rk_has_param(const Expr* e, const Expr* var) {
    if (!rk_contains(e, var)) return !rk_numeric(e);
    if (e->type != EXPR_FUNCTION) return false;
    for (size_t i = 0; i < e->data.function.arg_count; i++)
        if (rk_has_param(e->data.function.args[i], var)) return true;
    return false;
}

/* A growable list of owned expressions. */
typedef struct { Expr** a; size_t n, cap; } RkList;

static void rk_push(RkList* l, Expr* e) {
    if (l->n == l->cap) {
        l->cap = l->cap ? 2 * l->cap : 8;
        l->a = (Expr**)realloc(l->a, l->cap * sizeof(Expr*));
    }
    l->a[l->n++] = e;
}
static void rk_list_free(RkList* l) {
    for (size_t i = 0; i < l->n; i++) expr_free(l->a[i]);
    free(l->a);
    l->a = NULL;
    l->n = l->cap = 0;
}
/* h[items], evaluated; the list is emptied. */
static Expr* rk_collect(const char* h, RkList* l) {
    Expr* r = eval_and_free(rk_fn(h, l->a, l->n));
    free(l->a);
    l->a = NULL;
    l->n = l->cap = 0;
    return r;
}

/* Reduce[stmt, var (, dom), options] (stmt adopted); NULL when it declines. */
static Expr* rk_reduce(Expr* stmt, const Expr* var, const Expr* dom, const ReduceOpts* opts) {
    Expr* args[3] = { stmt, expr_copy((Expr*)var), dom ? expr_copy((Expr*)dom) : NULL };
    Expr* s = reduce_opts_build_solve(args, dom ? 3 : 2, opts);
    Expr** a = (Expr**)malloc(s->data.function.arg_count * sizeof(Expr*));
    for (size_t i = 0; i < s->data.function.arg_count; i++)
        a[i] = expr_copy(s->data.function.args[i]);
    Expr* r = eval_and_free(rk_fn(SYM_Reduce, a, s->data.function.arg_count));
    free(a);
    expr_free(s);
    if (rk_is(r, SYM_Reduce)) { expr_free(r); return NULL; }
    return r;
}

/* ------------------------------------------------------------------ *
 *  Branches  cond && t == v                                           *
 * ------------------------------------------------------------------ */

/* Calls `step` for every branch of the formula `f` (borrowed): `value` is v,
 * or NULL for a branch that leaves t free; `cond` (adopted) is the rest of the
 * conjunction.  `step` appends its result to `out` or returns false.  False
 * when a branch has another shape. */
typedef struct {
    const Expr* var;
    const Expr* dom;
    const ReduceOpts* opts;
    ReduceBaseSolver base;
    const Expr* expr;      /* what equals t: the kernel K(var), or u(var) */
    Expr* extra;           /* condition on every branch (borrowed) or NULL */
    const Expr* logb;      /* Log[b] of a symbolic base b (borrowed) or NULL */
    RkList out;            /* the resulting disjuncts */
} RkCtx;

typedef bool (*RkStep)(RkCtx* c, Expr* cond, const Expr* value);

static bool rk_each_branch(const Expr* f, const Expr* t, RkCtx* c, RkStep step) {
    if (rk_sym(f, SYM_False)) return true;
    size_t nb = rk_is(f, SYM_Or) ? f->data.function.arg_count : 1;
    for (size_t i = 0; i < nb; i++) {
        const Expr* b = rk_is(f, SYM_Or) ? f->data.function.args[i] : f;
        size_t nc = rk_is(b, SYM_And) ? b->data.function.arg_count : 1;
        RkList conds = { NULL, 0, 0 };
        const Expr* v = NULL;
        bool ok = true;
        for (size_t k = 0; k < nc && ok; k++) {
            const Expr* a = rk_is(b, SYM_And) ? b->data.function.args[k] : b;
            if (!rk_contains(a, t)) {
                rk_push(&conds, expr_copy((Expr*)a));
            } else if (!v && rk_is(a, SYM_Equal) && a->data.function.arg_count == 2
                       && expr_eq(a->data.function.args[0], t)
                       && !rk_contains(a->data.function.args[1], t)) {
                v = a->data.function.args[1];
            } else {
                ok = false;
            }
        }
        if (!ok) { rk_list_free(&conds); return false; }
        if (c->extra) rk_push(&conds, expr_copy(c->extra));
        if (!step(c, rk_collect(SYM_And, &conds), v)) return false;
    }
    return true;
}

/* ------------------------------------------------------------------ *
 *  Conditions on the integer parameters                               *
 * ------------------------------------------------------------------ */

/* The one C[k]-like constant of `e`, or NULL (none, or several). */
static bool rk_find_generated(const Expr* e, const char* head, const Expr** found) {
    if (rk_is(e, head) && e->data.function.arg_count == 1) {
        if (*found && !expr_eq(*found, e)) return false;
        *found = e;
        return true;
    }
    if (e->type != EXPR_FUNCTION) return true;
    for (size_t i = 0; i < e->data.function.arg_count; i++)
        if (!rk_find_generated(e->data.function.args[i], head, found)) return false;
    return true;
}

/* A branch of u(x) == w in which the variable has disappeared may fix the
 * family's own integer parameter: a == 0 && Pi + 2 Pi C[1] == 0.  The
 * parameter is eliminated when its value is decided: no integer makes this
 * conjunct true (the branch is empty), or one does, and then it is put in.
 * `b` (adopted) is a conjunction; returns the new one. */
static Expr* rk_fix_integer(Expr* b, const char* head) {
    if (!rk_is(b, SYM_And)) return b;
    for (size_t i = 0; i < b->data.function.arg_count; i++) {
        const Expr* eq = b->data.function.args[i];
        const Expr* ck = NULL;
        if (!rk_is(eq, SYM_Equal) || eq->data.function.arg_count != 2
            || !rk_find_generated(eq, head, &ck) || !ck) continue;
        bool integer = false;
        for (size_t k = 0; k < b->data.function.arg_count && !integer; k++) {
            const Expr* el = b->data.function.args[k];
            integer = rk_is(el, SYM_Element) && el->data.function.arg_count == 2
                   && expr_eq(el->data.function.args[0], ck)
                   && rk_sym(el->data.function.args[1], SYM_Integers);
        }
        if (!integer) continue;
        Expr* n = expr_new_symbol(intern_symbol("Reduce`n$"));
        Expr* en = eval_and_free(rk_fn2(SYM_ReplaceAll, expr_copy((Expr*)eq),
                                        rk_fn2(SYM_Rule, expr_copy((Expr*)ck), expr_copy(n))));
        Expr* s = rk_has_param(en, n) ? NULL
            : eval_and_free(rk_fn(SYM_Solve, (Expr*[]){ expr_copy(en), expr_copy(n),
                                                        expr_new_symbol(SYM_Integers) }, 3));
        expr_free(en);
        expr_free(n);
        if (rk_is(s, SYM_List) && s->data.function.arg_count == 0) {
            expr_free(s);
            expr_free(b);
            return expr_new_symbol(SYM_False);
        }
        const Expr* row = (rk_is(s, SYM_List) && s->data.function.arg_count == 1)
                        ? s->data.function.args[0] : NULL;
        const Expr* rule = (rk_is(row, SYM_List) && row->data.function.arg_count == 1)
                         ? row->data.function.args[0] : NULL;
        if (rk_is(rule, SYM_Rule) && rule->data.function.args[1]->type == EXPR_INTEGER) {
            Expr* nb = eval_and_free(rk_fn2(SYM_ReplaceAll, expr_copy(b),
                rk_fn2(SYM_Rule, expr_copy((Expr*)ck), expr_copy(rule->data.function.args[1]))));
            expr_free(s);
            expr_free(b);
            return rk_fix_integer(nb, head);
        }
        expr_free(s);
    }
    return b;
}

/* ------------------------------------------------------------------ *
 *  h(u(x)) == v                                                       *
 * ------------------------------------------------------------------ */

/* u(x) == w, reduced by Reduce itself. */
static bool rk_step_argument(RkCtx* c, Expr* cond, const Expr* value) {
    if (!value) { expr_free(cond); return false; }
    const char* head = intern_symbol(c->opts && c->opts->param_head ? c->opts->param_head : "C");
    /* The engines take symbols for parameters: C[k] travels as one. */
    const Expr* ck = NULL;
    bool one = rk_find_generated(value, head, &ck) && ck
            && !rk_contains(c->expr, ck);
    Expr* cs = one ? expr_new_symbol(intern_symbol("Reduce`c$")) : NULL;
    Expr* v1 = one ? eval_and_free(rk_fn2(SYM_ReplaceAll, expr_copy((Expr*)value),
                         rk_fn2(SYM_Rule, expr_copy((Expr*)ck), expr_copy(cs))))
                   : expr_copy((Expr*)value);
    Expr* r = rk_reduce(rk_fn2(SYM_Equal, expr_copy((Expr*)c->expr), v1),
                        c->var, c->dom, c->opts);
    if (!r) { expr_free(cs); expr_free(cond); return false; }
    if (one) r = eval_and_free(rk_fn2(SYM_ReplaceAll, r,
                     rk_fn2(SYM_Rule, cs, expr_copy((Expr*)ck))));
    size_t nb = rk_is(r, SYM_Or) ? r->data.function.arg_count : 1;
    for (size_t i = 0; i < nb; i++) {
        const Expr* b = rk_is(r, SYM_Or) ? r->data.function.args[i] : r;
        Expr* e = eval_and_free(rk_fn2(SYM_And, expr_copy(cond), expr_copy((Expr*)b)));
        if (c->logb) {
            /* Log[b] == 0 is the case b == 1, added by the caller */
            Expr* ne = rk_fn2(SYM_Unequal, expr_copy((Expr*)c->logb), expr_new_integer(0));
            Expr* eq = rk_fn2(SYM_Equal, expr_copy((Expr*)c->logb), expr_new_integer(0));
            Expr* b1 = rk_fn2(SYM_Unequal, expr_copy(c->logb->data.function.args[0]),
                              expr_new_integer(1));
            e = eval_and_free(rk_fn2(SYM_ReplaceAll, e, rk_fn2(SYM_List,
                    rk_fn2(SYM_Rule, ne, b1),
                    rk_fn2(SYM_Rule, eq, expr_new_symbol(SYM_False)))));
        }
        rk_push(&c->out, rk_contains(e, c->var) ? e : rk_fix_integer(e, head));
    }
    expr_free(r);
    expr_free(cond);
    return true;
}

/* K(x) == v (borrowed) for one kernel K, as a formula; NULL to decline. */
static Expr* rk_solve_kernel(const Expr* K, const Expr* v, const RkCtx* c) {
    /* An exponential is never 0: a value with parameters must not vanish.
     * Over the Reals the base solver states the sign. */
    Expr* nonzero = NULL;
    if (rk_is(K, SYM_Power) && !rk_contains(K->data.function.args[0], c->var)
        && !rk_numeric(v) && !rk_sym(c->dom, SYM_Reals))
    {
        Expr* num = eval_and_free(rk_fn1(SYM_Numerator, rk_fn1(SYM_Together, expr_copy((Expr*)v))));
        if (rk_is(num, SYM_Times)) {                       /* without its numeric factors */
            RkList fs = { NULL, 0, 0 };
            for (size_t i = 0; i < num->data.function.arg_count; i++)
                if (!rk_numeric(num->data.function.args[i]))
                    rk_push(&fs, expr_copy(num->data.function.args[i]));
            expr_free(num);
            num = rk_collect(SYM_Times, &fs);
        }
        nonzero = eval_and_free(rk_fn2(SYM_Unequal, num, expr_new_integer(0)));
    }
    /* K == h(u): the argument u, and h as a function of the symbol s. */
    Expr* s = expr_new_symbol(intern_symbol("Reduce`s$"));
    Expr *u = NULL, *hs = NULL, *extra = NULL, *zero = NULL;
    if (rk_is(K, SYM_Power) && K->data.function.arg_count == 2
        && !rk_contains(K->data.function.args[0], c->var)) {
        const Expr* b = K->data.function.args[0];
        u = expr_copy(K->data.function.args[1]);
        if (!rk_numeric(b)) {
            /* b^w is E^(w Log[b]) for b != 0, with Log[b] != 0 unless b is 1,
             * where the power is 1; 0^w is 0 where Re[w] > 0. */
            if (c->dom && rk_sym(c->dom, SYM_Reals)) { expr_free(u); expr_free(s); expr_free(nonzero); return NULL; }
            extra = rk_fn2(SYM_Unequal, expr_copy((Expr*)b), expr_new_integer(0));
            if (nonzero) { extra = eval_and_free(rk_fn2(SYM_And, extra, nonzero)); nonzero = NULL; }
            zero = eval_and_free(rk_fn2(SYM_Or,
                rk_fn2(SYM_And, rk_fn2(SYM_Equal, expr_copy((Expr*)b), expr_new_integer(1)),
                                rk_fn2(SYM_Equal, expr_copy((Expr*)v), expr_new_integer(1))),
                rk_fn(SYM_And, (Expr*[]){
                    rk_fn2(SYM_Equal, expr_copy((Expr*)b), expr_new_integer(0)),
                    rk_fn2(SYM_Equal, expr_copy((Expr*)v), expr_new_integer(0)),
                    rk_fn2(SYM_Greater, rk_fn1(SYM_Re, expr_copy(u)), expr_new_integer(0)) }, 3)));
            u = eval_and_free(rk_fn2(SYM_Times, u, rk_fn1(SYM_Log, expr_copy((Expr*)b))));
            hs = rk_fn2(SYM_Power, expr_new_symbol(SYM_E), expr_copy(s));
        } else {
            hs = rk_fn2(SYM_Power, expr_copy((Expr*)b), expr_copy(s));
        }
    } else if (K->data.function.arg_count == 1) {
        u = expr_copy(K->data.function.args[0]);
        hs = expr_new_function(expr_copy(K->data.function.head), (Expr*[]){ expr_copy(s) }, 1);
    }
    Expr* out = NULL;
    if (!u || (expr_eq(u, c->var) && !extra) || !rk_has_param(u, c->var)) {
        /* Nothing parametric inside: the generic solver has every case. */
        Expr* r = eval_and_free(rk_fn2(SYM_Plus, expr_copy((Expr*)K),
                      rk_fn2(SYM_Times, expr_new_integer(-1), expr_copy((Expr*)v))));
        out = c->base(r, c->var, c->dom, c->opts);
        expr_free(r);
    } else {
        Expr* r = eval_and_free(rk_fn2(SYM_Plus, hs,
                      rk_fn2(SYM_Times, expr_new_integer(-1), expr_copy((Expr*)v))));
        hs = NULL;
        Expr* f = c->base(r, s, c->dom, c->opts);
        expr_free(r);
        if (f) {
            RkCtx in = *c;
            in.expr = u;
            in.extra = extra;
            Expr* lb = extra ? eval_and_free(rk_fn1(SYM_Log, expr_copy(K->data.function.args[0]))) : NULL;
            in.logb = rk_is(lb, SYM_Log) ? lb : NULL;
            in.out = (RkList){ NULL, 0, 0 };
            if (rk_each_branch(f, s, &in, rk_step_argument)) {
                if (zero) { rk_push(&in.out, zero); zero = NULL; }
                out = rk_collect(SYM_Or, &in.out);
            } else {
                rk_list_free(&in.out);
            }
            expr_free(lb);
            expr_free(f);
        }
    }
    if (out && nonzero) {
        RkList l = { NULL, 0, 0 };
        size_t nb = rk_is(out, SYM_Or) ? out->data.function.arg_count : 1;
        for (size_t i = 0; i < nb; i++)
            rk_push(&l, eval_and_free(rk_fn2(SYM_And, expr_copy(nonzero),
                expr_copy(rk_is(out, SYM_Or) ? out->data.function.args[i] : out))));
        expr_free(out);
        out = rk_collect(SYM_Or, &l);
    }
    expr_free(hs); expr_free(u); expr_free(s); expr_free(extra); expr_free(zero);
    expr_free(nonzero);
    return out;
}

/* ------------------------------------------------------------------ *
 *  P(K(x)) == 0                                                       *
 * ------------------------------------------------------------------ */

/* The non-polynomial functions of var in `e`; false when var also occurs
 * outside one (x E^x) or under a shape not handled. */
static bool rk_kernels(const Expr* e, const Expr* var, RkList* ks) {
    if (!rk_contains(e, var)) return true;
    if (e->type != EXPR_FUNCTION || expr_eq(e, var)) return false;
    bool walk = rk_is(e, SYM_Plus) || rk_is(e, SYM_Times);
    if (rk_is(e, SYM_Power) && e->data.function.arg_count == 2
        && e->data.function.args[1]->type == EXPR_INTEGER
        && e->data.function.args[1]->data.integer > 0)
        return rk_kernels(e->data.function.args[0], var, ks);
    if (walk) {
        for (size_t i = 0; i < e->data.function.arg_count; i++)
            if (!rk_kernels(e->data.function.args[i], var, ks)) return false;
        return true;
    }
    for (size_t i = 0; i < ks->n; i++) if (expr_eq(ks->a[i], e)) return true;
    rk_push(ks, expr_copy((Expr*)e));
    return true;
}

/* `e` with the kernel ks[i] replaced by t^n[i], built structurally. */
static Expr* rk_subst(const Expr* e, const RkList* ks, const int64_t* n, const Expr* t) {
    for (size_t i = 0; i < ks->n; i++)
        if (expr_eq(ks->a[i], e))
            return rk_fn2(SYM_Power, expr_copy((Expr*)t), expr_new_integer(n[i]));
    if (e->type != EXPR_FUNCTION) return expr_copy((Expr*)e);
    Expr** a = (Expr**)malloc((e->data.function.arg_count + 1) * sizeof(Expr*));
    for (size_t i = 0; i < e->data.function.arg_count; i++)
        a[i] = rk_subst(e->data.function.args[i], ks, n, t);
    Expr* r = expr_new_function(expr_copy(e->data.function.head), a, e->data.function.arg_count);
    free(a);
    return r;
}

static int64_t rk_gcd(int64_t a, int64_t b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { int64_t r = a % b; a = b; b = r; }
    return a;
}

/* Exponentials of one base with commensurable exponents are powers of one of
 * them: E^(2 x), E^x, E^(-3 x/2) are T^4, T^2, T^-3 for T == E^(x/2).  Fills n
 * and returns T (owned), or NULL. */
static Expr* rk_common_exponential(const RkList* ks, const Expr* var, int64_t* n) {
    const int64_t lim = INT64_C(1) << 20;      /* keeps the products below exact */
    for (size_t i = 0; i < ks->n; i++)
        if (!rk_is(ks->a[i], SYM_Power) || ks->a[i]->data.function.arg_count != 2
            || rk_contains(ks->a[i]->data.function.args[0], var)
            || !expr_eq(ks->a[i]->data.function.args[0], ks->a[0]->data.function.args[0]))
            return NULL;
    int64_t* p = (int64_t*)malloc(ks->n * sizeof(int64_t));
    int64_t* q = (int64_t*)malloc(ks->n * sizeof(int64_t));
    int64_t l = 1, g = 0;
    bool ok = true;
    for (size_t i = 0; i < ks->n && ok; i++) {
        Expr* r = eval_and_free(rk_fn1(SYM_Together, rk_fn2(SYM_Times,
            expr_copy(ks->a[i]->data.function.args[1]),
            rk_fn2(SYM_Power, expr_copy(ks->a[0]->data.function.args[1]), expr_new_integer(-1)))));
        const Expr* num = rk_is(r, SYM_Rational) ? r->data.function.args[0] : r;
        const Expr* den = rk_is(r, SYM_Rational) ? r->data.function.args[1] : NULL;
        ok = num->type == EXPR_INTEGER && (!den || den->type == EXPR_INTEGER);
        if (ok) {
            p[i] = num->data.integer;
            q[i] = den ? den->data.integer : 1;
            l = l / rk_gcd(l, q[i]) * q[i];
            ok = p[i] != 0 && p[i] < lim && p[i] > -lim && q[i] < lim && l < lim;
        }
        expr_free(r);
    }
    for (size_t i = 0; i < ks->n && ok; i++) { n[i] = p[i] * (l / q[i]); g = rk_gcd(g, n[i]); }
    Expr* T = NULL;
    if (ok) {
        for (size_t i = 0; i < ks->n; i++) n[i] /= g;
        /* T^(l/g) == ks[0] in exponents: exponent of T = e0 g / l */
        Expr* w = eval_and_free(rk_fn2(SYM_Times,
            rk_fn2(SYM_Times, expr_new_integer(g),
                   rk_fn2(SYM_Power, expr_new_integer(l), expr_new_integer(-1))),
            expr_copy(ks->a[0]->data.function.args[1])));
        T = rk_fn2(SYM_Power, expr_copy(ks->a[0]->data.function.args[0]), w);
    }
    free(p);
    free(q);
    return T;
}

/* Over the Reals the kernel's own range condition often implies that the
 * leading coefficient does not vanish (a < 0 && b < 0 || a > 0 && b > 0 and
 * a != 0): such a p != 0 is dropped from the conjunction `b` (adopted). */
static Expr* rk_drop_implied(Expr* b, const Expr* var) {
    if (!rk_is(b, SYM_And)) return b;
    size_t n = b->data.function.arg_count;
    for (size_t i = 0; i < n; i++) {
        const Expr* ne = b->data.function.args[i];
        if (!rk_is(ne, SYM_Unequal)) continue;
        RkList hyp = { NULL, 0, 0 }, rest = { NULL, 0, 0 };
        for (size_t k = 0; k < n; k++) {
            const Expr* a = b->data.function.args[k];
            if (k == i) continue;
            rk_push(&rest, expr_copy((Expr*)a));
            if (!rk_contains(a, var) && !rk_is(a, SYM_Element)) rk_push(&hyp, expr_copy((Expr*)a));
        }
        bool implied = false;
        if (hyp.n > 0) {
            rk_push(&hyp, rk_fn2(SYM_Equal, expr_copy(ne->data.function.args[0]),
                                 expr_copy(ne->data.function.args[1])));
            Expr* h = rk_collect(SYM_And, &hyp);
            Expr* vs = eval_and_free(rk_fn1(SYM_Variables, expr_copy(ne->data.function.args[0])));
            if (rk_is(vs, SYM_List) && vs->data.function.arg_count == 1) {
                Expr* r = eval_and_free(rk_fn(SYM_Reduce, (Expr*[]){ expr_copy(h),
                    expr_copy(vs->data.function.args[0]), expr_new_symbol(SYM_Reals) }, 3));
                implied = rk_sym(r, SYM_False);
                expr_free(r);
            }
            expr_free(vs);
            expr_free(h);
        }
        if (implied) {
            expr_free(b);
            return rk_drop_implied(rk_collect(SYM_And, &rest), var);
        }
        rk_list_free(&hyp);
        rk_list_free(&rest);
    }
    return b;
}

static bool rk_step_kernel(RkCtx* c, Expr* cond, const Expr* value) {
    if (!value) { rk_push(&c->out, cond); return true; }    /* P vanishes identically */
    Expr* r = rk_solve_kernel(c->expr, value, c);
    if (!r) { expr_free(cond); return false; }
    size_t nb = rk_is(r, SYM_Or) ? r->data.function.arg_count : 1;
    for (size_t i = 0; i < nb; i++) {
        Expr* b = eval_and_free(rk_fn2(SYM_And, expr_copy(cond),
            expr_copy(rk_is(r, SYM_Or) ? r->data.function.args[i] : r)));
        rk_push(&c->out, rk_sym(c->dom, SYM_Reals) ? rk_drop_implied(b, c->var) : b);
    }
    expr_free(r);
    expr_free(cond);
    return true;
}

/* The product W of the variable-dependent factors of the only term of `e` with
 * the variable, when a parameter multiplies it (A W + B, A not a number);
 * *linear is then A t + B. */
static Expr* rk_single_term(const Expr* e, const Expr* var, const Expr* tv, Expr** linear) {
    const Expr* t = NULL;
    size_t n = rk_is(e, SYM_Plus) ? e->data.function.arg_count : 1;
    for (size_t i = 0; i < n; i++) {
        const Expr* ti = rk_is(e, SYM_Plus) ? e->data.function.args[i] : e;
        if (!rk_contains(ti, var)) continue;
        if (t) return NULL;
        t = ti;
    }
    if (!rk_is(t, SYM_Times)) return NULL;
    RkList dep = { NULL, 0, 0 };
    bool param = false;
    for (size_t i = 0; i < t->data.function.arg_count; i++) {
        Expr* f = t->data.function.args[i];
        if (rk_contains(f, var)) rk_push(&dep, expr_copy(f));
        else if (!rk_numeric(f)) param = true;
    }
    Expr* W = rk_collect(SYM_Times, &dep);
    if (!param) { expr_free(W); return NULL; }
    RkList sum = { NULL, 0, 0 }, prod = { NULL, 0, 0 };
    for (size_t i = 0; i < n; i++) {
        const Expr* ti = rk_is(e, SYM_Plus) ? e->data.function.args[i] : e;
        if (ti != t) rk_push(&sum, expr_copy((Expr*)ti));
    }
    rk_push(&prod, expr_copy((Expr*)tv));
    for (size_t i = 0; i < t->data.function.arg_count; i++)
        if (!rk_contains(t->data.function.args[i], var))
            rk_push(&prod, expr_copy(t->data.function.args[i]));
    rk_push(&sum, rk_collect(SYM_Times, &prod));
    *linear = rk_collect(SYM_Plus, &sum);
    return W;
}

static Expr* rk_polynomial_in_kernel(const Expr* resid, RkCtx* c) {
    RkList ks = { NULL, 0, 0 };
    Expr *K = NULL, *P = NULL, *out = NULL;
    Expr* t = expr_new_symbol(intern_symbol("Reduce`t$"));
    int64_t* n = NULL;
    if (!rk_kernels(resid, c->var, &ks) || ks.n == 0) {
        /* A W(x) + B, W any function (x E^x): W is the kernel. */
        K = rk_single_term(resid, c->var, t, &P);
    } else {
        n = (int64_t*)malloc(ks.n * sizeof(int64_t));
        if (ks.n == 1) { n[0] = 1; K = expr_copy(ks.a[0]); }
        else K = rk_common_exponential(&ks, c->var, n);
        int64_t lo = 0;
        for (size_t i = 0; K && i < ks.n; i++) if (n[i] < lo) lo = n[i];
        /* times T^-lo, which never vanishes (several kernels: exponentials) */
        if (K) P = eval_and_free(rk_fn1(SYM_Expand, rk_fn2(SYM_Times,
            rk_fn2(SYM_Power, expr_copy(t), expr_new_integer(-lo)),
            rk_subst(resid, &ks, n, t))));
    }
    if (K) {
        Expr* f = rk_reduce(rk_fn2(SYM_Equal, P, expr_new_integer(0)), t, c->dom, c->opts);
        if (f) {
            c->expr = K;
            if (rk_each_branch(f, t, c, rk_step_kernel)) out = rk_collect(SYM_Or, &c->out);
            else rk_list_free(&c->out);
            expr_free(f);
        }
    }
    expr_free(t);
    free(n);
    expr_free(K);
    rk_list_free(&ks);
    return out;
}

/* ------------------------------------------------------------------ *
 *  f1 f2 ... == 0                                                     *
 * ------------------------------------------------------------------ */

/* The functions that vanish at the poles of the trigonometric and hyperbolic
 * functions in `e`: Sin[u] for Cot[u] and Csc[u], and so on. */
static void rk_trig_poles(const Expr* e, const Expr* var, RkList* l) {
    if (e->type != EXPR_FUNCTION || !rk_contains(e, var)) return;
    const char* d = (rk_is(e, SYM_Cot) || rk_is(e, SYM_Csc)) ? SYM_Sin
                  : (rk_is(e, SYM_Tan) || rk_is(e, SYM_Sec)) ? SYM_Cos
                  : (rk_is(e, SYM_Coth) || rk_is(e, SYM_Csch)) ? SYM_Sinh
                  : (rk_is(e, SYM_Tanh) || rk_is(e, SYM_Sech)) ? SYM_Cosh : NULL;
    if (d && e->data.function.arg_count == 1) {
        Expr* b = rk_fn1(d, expr_copy(e->data.function.args[0]));
        bool seen = false;
        for (size_t i = 0; i < l->n && !seen; i++) seen = expr_eq(l->a[i], b);
        if (seen) expr_free(b);
        else rk_push(l, b);
    }
    for (size_t i = 0; i < e->data.function.arg_count; i++)
        rk_trig_poles(e->data.function.args[i], var, l);
}

static Expr* rk_product(const Expr* resid, RkCtx* c) {
    if (!rk_is(resid, SYM_Times)) return NULL;
    RkList pl = { NULL, 0, 0 };
    Expr* sb = solve_canon_singular_bases(resid, c->var);
    for (size_t i = 0; i < sb->data.function.arg_count; i++)
        rk_push(&pl, expr_copy(sb->data.function.args[i]));
    expr_free(sb);
    rk_trig_poles(resid, c->var, &pl);
    Expr* bases = expr_new_function(expr_new_symbol(SYM_List), pl.a, pl.n);
    free(pl.a);
    for (size_t i = 0; i < resid->data.function.arg_count; i++) {
        const Expr* f = resid->data.function.args[i];
        bool dep = rk_contains(f, c->var);
        if (rk_is(f, SYM_Power) && f->data.function.arg_count == 2) {
            const Expr* e = f->data.function.args[1];
            bool num = e->type == EXPR_INTEGER || rk_is(e, SYM_Rational);
            const Expr* p = rk_is(e, SYM_Rational) ? e->data.function.args[0] : e;
            if (dep && !rk_contains(f->data.function.args[0], c->var)) {
                if (rk_numeric(f->data.function.args[0])) continue;      /* 2^x != 0 */
                expr_free(bases); rk_list_free(&c->out);
                return NULL;                                             /* a^x */
            }
            if (num && p->type == EXPR_INTEGER) {
                if (p->data.integer < 0) continue;              /* a pole, no zero */
                f = f->data.function.args[0];
            }
        }
        if (!dep && rk_numeric(f)) continue;
        RkList st = { NULL, 0, 0 };
        rk_push(&st, rk_fn2(SYM_Equal, expr_copy((Expr*)f), expr_new_integer(0)));
        for (size_t j = 0; j < bases->data.function.arg_count; j++)
            rk_push(&st, rk_fn2(SYM_Unequal, expr_copy(bases->data.function.args[j]),
                                expr_new_integer(0)));
        Expr* s = rk_collect(SYM_And, &st);
        Expr* r = rk_reduce(s, c->var, c->dom, c->opts);
        if (!r) { expr_free(bases); rk_list_free(&c->out); return NULL; }
        rk_push(&c->out, r);
    }
    expr_free(bases);
    return rk_collect(SYM_Or, &c->out);
}

Expr* reduce_product_equation(const Expr* resid, const Expr* var, const Expr* dom,
                              const ReduceOpts* opts) {
    size_t dep = 0;
    for (size_t i = 0; rk_is(resid, SYM_Times) && i < resid->data.function.arg_count; i++)
        if (rk_contains(resid->data.function.args[i], var)) dep++;
    if (dep < 2) return NULL;
    RkCtx c = { var, dom, opts, NULL, NULL, NULL, NULL, { NULL, 0, 0 } };
    return rk_product(resid, &c);
}

Expr* reduce_kernel_equation(const Expr* resid, const Expr* var, const Expr* dom,
                             const ReduceOpts* opts, ReduceBaseSolver base) {
    if (!rk_has_param(resid, var)) return NULL;
    RkCtx c = { var, dom, opts, base, NULL, NULL, NULL, { NULL, 0, 0 } };
    Expr* r = rk_product(resid, &c);
    if (!r) r = rk_polynomial_in_kernel(resid, &c);
    return r;
}
