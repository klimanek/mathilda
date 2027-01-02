/*
 * solve_restrict.c -- see solve_restrict.h.
 */
#include "solve_restrict.h"

#include <stdbool.h>
#include <stdlib.h>

#include "eval.h"
#include "sym_names.h"

typedef struct { Expr** a; size_t n, cap; } SrList;

static void sr_push(SrList* l, Expr* e) {
    if (l->n == l->cap) {
        l->cap = l->cap ? 2 * l->cap : 8;
        l->a = (Expr**)realloc(l->a, l->cap * sizeof(Expr*));
    }
    l->a[l->n++] = e;
}
static void sr_free(SrList* l) {
    for (size_t i = 0; i < l->n; i++) expr_free(l->a[i]);
    free(l->a);
}
static bool sr_has(const SrList* l, const Expr* e) {
    for (size_t i = 0; i < l->n; i++) if (expr_eq(l->a[i], e)) return true;
    return false;
}
static bool sr_is(const Expr* e, const char* h) {
    return e && e->type == EXPR_FUNCTION && e->data.function.head->type == EXPR_SYMBOL
        && e->data.function.head->data.symbol.name == h;
}
static Expr* sr_fn2(const char* h, Expr* a, Expr* b) {
    return expr_new_function(expr_new_symbol(h), (Expr*[]){ a, b }, 2);
}

/* The symbols of `e` that stand for a number: arguments that are neither
 * numeric constants nor truth values. */
static void sr_symbols(const Expr* e, SrList* l) {
    if (e->type == EXPR_SYMBOL) {
        const char* n = e->data.symbol.name;
        if (n == SYM_True || n == SYM_False || sr_has(l, e)) return;
        Expr* q = eval_and_free(expr_new_function(expr_new_symbol(SYM_NumericQ),
                                                  (Expr*[]){ expr_copy((Expr*)e) }, 1));
        bool constant = q->type == EXPR_SYMBOL && q->data.symbol.name == SYM_True;
        expr_free(q);
        if (!constant) sr_push(l, expr_copy((Expr*)e));
        return;
    }
    if (e->type != EXPR_FUNCTION) return;
    /* Inequality[10, Less, x, Less, 30]: the odd arguments are operators */
    size_t step = sr_is(e, SYM_Inequality) ? 2 : 1;
    for (size_t i = 0; i < e->data.function.arg_count; i += step)
        sr_symbols(e->data.function.args[i], l);
}

/* Does the exact `v` lie in `dom`: 1, 0, or -1 when not decided (or symbolic)? */
static int sr_member(const Expr* v, const Expr* dom) {
    Expr* q = eval_and_free(sr_fn2(SYM_Element, expr_copy((Expr*)v), expr_copy((Expr*)dom)));
    int r = -1;
    if (q->type == EXPR_SYMBOL && q->data.symbol.name == SYM_True) r = 1;
    if (q->type == EXPR_SYMBOL && q->data.symbol.name == SYM_False) r = 0;
    expr_free(q);
    return r;
}

/* Is `v` a rational function, with rational coefficients, of its symbols?  Its
 * value is then rational wherever the symbols are. */
static bool sr_rational_function(const Expr* v) {
    if (v->type == EXPR_INTEGER || v->type == EXPR_BIGINT) return true;
    if (v->type == EXPR_SYMBOL) {
        SrList l = { NULL, 0, 0 };
        sr_symbols(v, &l);
        bool sym = l.n > 0;
        sr_free(&l);
        return sym;
    }
    if (sr_is(v, SYM_Rational)) return true;
    if (sr_is(v, SYM_Power) && v->data.function.arg_count == 2)
        return v->data.function.args[1]->type == EXPR_INTEGER
            && sr_rational_function(v->data.function.args[0]);
    if (!sr_is(v, SYM_Plus) && !sr_is(v, SYM_Times)) return false;
    for (size_t i = 0; i < v->data.function.arg_count; i++)
        if (!sr_rational_function(v->data.function.args[i])) return false;
    return true;
}

/* Element[a | b | ..., dom] for the non-empty list (emptied). */
static Expr* sr_element(SrList* l, const Expr* dom) {
    Expr* a = l->n == 1 ? l->a[0]
                        : expr_new_function(expr_new_symbol(SYM_Alternatives), l->a, l->n);
    free(l->a);
    l->a = NULL;
    l->n = l->cap = 0;
    return sr_fn2(SYM_Element, a, expr_copy((Expr*)dom));
}

Expr* solve_restrict_rows(Expr* sols, const Expr* dom) {
    bool rationals = dom->data.symbol.name == SYM_Rationals;
    SrList rows = { NULL, 0, 0 };
    for (size_t i = 0; i < sols->data.function.arg_count; i++) {
        const Expr* row = sols->data.function.args[i];
        size_t n = row->data.function.arg_count;
        SrList need = { NULL, 0, 0 };
        bool drop = false;
        for (size_t j = 0; j < n && !drop; j++) {
            const Expr* v = row->data.function.args[j]->data.function.args[1];
            if (sr_is(v, SYM_ConditionalExpression)) v = v->data.function.args[0];
            sr_symbols(v, &need);
            SrList own = { NULL, 0, 0 };
            sr_symbols(v, &own);
            if (own.n == 0) {
                int q = sr_member(v, dom);
                if (q == 0) drop = true;
                if (q < 0) sr_push(&need, expr_copy((Expr*)v));
            } else if (!(rationals && sr_rational_function(v)) && !sr_has(&need, v)) {
                sr_push(&need, expr_copy((Expr*)v));
            }
            sr_free(&own);
        }
        if (drop) { sr_free(&need); continue; }
        if (need.n == 0) { free(need.a); sr_push(&rows, expr_copy((Expr*)row)); continue; }
        Expr* cond = sr_element(&need, dom);
        Expr** rules = (Expr**)malloc(n * sizeof(Expr*));
        for (size_t j = 0; j < n; j++) {
            const Expr* rule = row->data.function.args[j];
            const Expr* v = rule->data.function.args[1];
            Expr* c = expr_copy(cond);
            if (sr_is(v, SYM_ConditionalExpression)) {
                c = sr_fn2(SYM_And, c, expr_copy(v->data.function.args[1]));
                v = v->data.function.args[0];
            }
            rules[j] = sr_fn2(SYM_Rule, expr_copy(rule->data.function.args[0]),
                              sr_fn2(SYM_ConditionalExpression, expr_copy((Expr*)v), c));
        }
        sr_push(&rows, expr_new_function(expr_new_symbol(SYM_List), rules, n));
        free(rules);
        expr_free(cond);
    }
    expr_free(sols);
    Expr* out = expr_new_function(expr_new_symbol(SYM_List), rows.a, rows.n);
    free(rows.a);
    return out;
}

/* The value v of a top-level conjunct x == v of the branch b, or NULL. */
static const Expr* sr_bound_value(const Expr* b, const Expr* x) {
    size_t n = sr_is(b, SYM_And) ? b->data.function.arg_count : 1;
    for (size_t i = 0; i < n; i++) {
        const Expr* c = sr_is(b, SYM_And) ? b->data.function.args[i] : b;
        if (!sr_is(c, SYM_Equal) || c->data.function.arg_count != 2) continue;
        if (expr_eq(c->data.function.args[0], x)) return c->data.function.args[1];
        if (expr_eq(c->data.function.args[1], x)) return c->data.function.args[0];
    }
    return NULL;
}

/* The parameters of `expr`: its symbols without the unknowns. */
static SrList sr_parameters(const Expr* expr, Expr* const* vars, int nv) {
    SrList all = { NULL, 0, 0 }, syms = { NULL, 0, 0 };
    sr_symbols(expr, &all);
    for (size_t i = 0; i < all.n; i++) {
        bool unknown = false;
        for (int v = 0; v < nv; v++) if (expr_eq(all.a[i], vars[v])) unknown = true;
        if (!unknown) sr_push(&syms, expr_copy(all.a[i]));
    }
    sr_free(&all);
    return syms;
}

Expr* solve_statement_parameters(const Expr* expr, Expr* const* vars, int nv) {
    SrList l = sr_parameters(expr, vars, nv);
    Expr* out = expr_new_function(expr_new_symbol(SYM_List), l.a, l.n);
    free(l.a);
    return out;
}

Expr* solve_restrict_formula(Expr* f, const Expr* expr, Expr* const* vars, int nv,
                             const Expr* dom) {
    if (f->type == EXPR_SYMBOL && f->data.symbol.name == SYM_False) return f;
    /* parameters first, then the unknowns in the given order */
    SrList syms = sr_parameters(expr, vars, nv);
    for (int v = 0; v < nv; v++) sr_push(&syms, expr_copy(vars[v]));

    SrList points = { NULL, 0, 0 }, rest = { NULL, 0, 0 };
    size_t nb = sr_is(f, SYM_Or) ? f->data.function.arg_count : 1;
    for (size_t i = 0; i < nb; i++) {
        const Expr* b = sr_is(f, SYM_Or) ? f->data.function.args[i] : f;
        bool drop = false, open = false;
        for (size_t k = 0; k < syms.n && !drop; k++) {
            const Expr* v = sr_bound_value(b, syms.a[k]);
            int q = v ? sr_member(v, dom) : -1;
            if (q == 0) drop = true;
            if (q < 0) open = true;
        }
        if (drop) continue;
        sr_push(open ? &rest : &points, expr_copy((Expr*)b));
    }
    expr_free(f);
    if (rest.n > 0) {
        Expr* any = rest.n == 1 ? rest.a[0]
            : expr_new_function(expr_new_symbol(SYM_Or), rest.a, rest.n);
        free(rest.a);
        sr_push(&points, sr_fn2(SYM_And, sr_element(&syms, dom), any));
    } else {
        sr_free(&syms);
        free(rest.a);
    }
    Expr* out = expr_new_function(expr_new_symbol(SYM_Or), points.a, points.n);
    free(points.a);
    return eval_and_free(out);
}

Expr* solve_restrict_prime_bounds(const Expr* expr, Expr* const* vars, int nv) {
    Expr** a = (Expr**)malloc(((size_t)nv + 1) * sizeof(Expr*));
    a[0] = expr_copy((Expr*)expr);
    if (sr_is(a[0], SYM_List)) {                       /* a List of conjuncts */
        expr_free(a[0]);
        size_t n = expr->data.function.arg_count;
        Expr** c = (Expr**)malloc((n ? n : 1) * sizeof(Expr*));
        for (size_t i = 0; i < n; i++) c[i] = expr_copy(expr->data.function.args[i]);
        a[0] = expr_new_function(expr_new_symbol(SYM_And), c, n);
        free(c);
    }
    for (int i = 0; i < nv; i++)
        a[i + 1] = sr_fn2(SYM_GreaterEqual, expr_copy(vars[i]), expr_new_integer(2));
    Expr* out = eval_and_free(expr_new_function(expr_new_symbol(SYM_And), a, (size_t)nv + 1));
    free(a);
    return out;
}
