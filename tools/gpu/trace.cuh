#pragma once
#include "export/tags.h"

struct Term { U tag, a, b; };
struct Step { U op, prop, a, b, off, len; };
struct Header { U nt, ns, root, goal, theory, classical, nh; };
static_assert(sizeof(Term)==12 && sizeof(Step)==24 && sizeof(Header)==28);
constexpr U NONE = ~0u;
#include "axioms.cuh"

struct Trace {
    Header h;
    const Term *t;
    const Step *s;
    const U *hyps;

    HD explicit Trace(const U *p) : h(*reinterpret_cast<const Header*>(p)),
        t(reinterpret_cast<const Term*>(p+7)), s(reinterpret_cast<const Step*>(t+h.nt)),
        hyps(reinterpret_cast<const U*>(s+h.ns)) {}

    HD Trace(Header header, const Term *terms, const Step *steps, const U *sets)
        : h(header), t(terms), s(steps), hyps(sets) {}

    HD bool term(U i) const {
        Term x = t[i];
        if (x.tag) return x.tag == 1 && x.a < i && x.b < i;
        if (x.a > AT_MEM || (x.a != AT_PARAM && x.b)) return false;
        if (!h.theory) return x.a != AT_MEM;
        return !(x.a >= AT_ZERO && x.a <= AT_MUL) && !(x.a >= AT_LE && x.a <= AT_SUB)
            && x.a != AT_NATP && x.a != AT_PHI;
    }
    HD bool atom(U i, U kind) const {
        return i < h.nt && t[i].tag == 0 && t[i].a == kind;
    }
    HD bool app(U i, U& f, U& x) const {
        if (i >= h.nt || t[i].tag != 1 || t[i].a >= i || t[i].b >= i) return false;
        f = t[i].a; x = t[i].b;
        return true;
    }
    HD bool binary(U i, U kind, U& a, U& b) const {
        U f, g;
        return app(i, f, b) && app(f, g, a) && atom(g, kind);
    }
    HD bool span(Step x) const { return x.off <= h.nh && x.len <= h.nh-x.off; }
    // Merge sorted immutable premise sets. Deduction must remove an existing entry.
    HD bool merge(Step out, Step a, Step b, U drop = NONE) const {
        if (!span(a) || !span(b)) return false;
        U l=0, r=0, k=0;
        bool found = false;
        while (l<a.len || r<b.len) {
            U x = l<a.len ? hyps[a.off+l] : NONE;
            U y = r<b.len ? hyps[b.off+r] : NONE;
            U v = x<y ? x : y;
            if (v >= h.nt) return false;
            l += x==v; r += y==v;
            if (v == drop) found = true;
            else if (k >= out.len || hyps[out.off+k++] != v) return false;
        }
        return k == out.len && (drop == NONE || found);
    }
    // Tri-state search. A stack/budget failure must not establish freshness.
    HD int occurs(U root, U key, bool argsOnly) const {
        U stack[96], n=0, fuel=1000000;
        stack[n++] = root;
        while (n) {
            U i = stack[--n];
            if (i >= h.nt) return -1;
            if (i == key) return 1;
            if (i < key) continue;
            while (t[i].tag) {
                if (!fuel-- || n>=96 || t[i].a>=i || t[i].b>=i) return -1;
                stack[n++] = t[i].b;
                i = t[i].a;
                if (!argsOnly && i == key) return 1;
                if (i < key) break;
            }
        }
        return 0;
    }
    HD bool fresh(Step out, U pred, U param) const {
        if (!atom(param, AT_PARAM) || occurs(pred,param,false)!=0) return false;
        for (U i=0; i<out.len; ++i)
            if (occurs(hyps[out.off+i],param,false)!=0) return false;
        return true;
    }
    // Recover the unique differing argument without expanding the shared DAG.
    // No replacement in an application head or a partial application prefix.
    HD bool rewrite(U before, U after, U lhs, U rhs) const {
        if (before == after) return lhs == rhs && occurs(before,lhs,true)==1;
        bool argument = true;
        for (;;) {
            if (argument && before==lhs && after==rhs) return true;
            U f,x,g,y;
            if (!app(before,f,x) || !app(after,g,y) || (f!=g && x!=y)) return false;
            argument = f==g;
            before = argument ? x : f;
            after = argument ? y : g;
        }
    }
    HD bool step(U i) const {
        Step o = s[i];
        if (o.prop>=h.nt || !span(o) || (i==h.root && (o.len || o.prop!=h.goal))) return false;
        for (U j=0; j<o.len; ++j) {
            U v = hyps[o.off+j];
            if (v>=h.nt || (j && hyps[o.off+j-1]>=v)) return false;
        }
        if (o.op == OP_ASSUME) return o.a==NONE && o.b==NONE && o.len==1 && hyps[o.off]==o.prop;
        if (o.op >= OP_AX_FALSE_ELIM) return o.op<=OP_AX_CHOICE && o.a==NONE && o.b==NONE
            && !o.len && axiom(t,h.nt,o.prop,o.op,h.theory,h.classical);
        bool two = o.op==OP_MP || o.op==OP_REWRITE || o.op==OP_REWRITE_AT || o.op==OP_EX_ELIM;
        if (o.a>=i || (two ? o.b>=i : o.b!=NONE)) return false;
        Step a = s[o.a], b = two ? s[o.b] : Step{};
        U l,r,x,y,f,g,u,v;
        if (o.op==OP_DEDUCT) return binary(o.prop,AT_IMP,l,r) && r==a.prop && merge(o,a,b,l);
        if (!merge(o,a,b)) return false;
        switch (o.op) {
        case OP_MP:
            return binary(b.prop,AT_IMP,l,r) && l==a.prop && r==o.prop;
        case OP_CONGR: case OP_CONGR_FUN:
            return binary(a.prop,AT_EQ,l,r) && binary(o.prop,AT_EQ,x,y)
                && app(x,f,u) && app(y,g,v)
                && (o.op==OP_CONGR ? f==l && g==r && u==v : u==l && v==r && f==g);
        case OP_REWRITE: case OP_REWRITE_AT:
            return binary(a.prop,AT_EQ,l,r) && rewrite(b.prop,o.prop,l,r);
        case OP_FORALL_INTRO:
            return app(o.prop,f,x) && atom(f,AT_FORALL) && app(a.prop,g,y) && x==g && fresh(o,x,y);
        case OP_EX_ELIM:
            return app(a.prop,f,x) && atom(f,AT_EXISTS) && binary(b.prop,AT_IMP,l,r)
                && r==o.prop && app(l,g,y) && g==x && fresh(o,x,y) && occurs(r,y,false)==0;
        default: return false;
        }
    }
};
