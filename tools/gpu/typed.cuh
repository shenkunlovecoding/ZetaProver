#pragma once
#include "trace.cuh"

// Only syntax can be shared. Type variables and proof references never escape
// their script. NONE owner means ground syntax (no parameter anywhere below).
struct Scope { U theory, owner, paramType; };
struct Type { U from, to; };
struct Witness { U term, type, fn, arg; };
struct Document {
    Header h;
    U id, ntypes, nw, steps, sets, types, witnesses, roots;
};
struct Arena {
    const Term *terms;
    const Scope *scope;
    U nt;
    HD bool visible(U i, U doc, U theory) const {
        return i<nt && scope[i].theory==theory && (scope[i].owner==NONE || scope[i].owner==doc);
    }
    HD bool valid(U i, U docs) const {
        Scope m=scope[i];
        Header h{};
        h.theory=m.theory;
        if (m.theory>2 || (m.owner!=NONE && m.owner>=docs) ||
            !Trace(h,terms,nullptr,nullptr).term(i)) return false;
        Term t=terms[i];
        if (!t.tag) return t.a==AT_PARAM ? m.owner!=NONE : m.owner==NONE;
        return visible(t.a,m.owner,m.theory) && visible(t.b,m.owner,m.theory) &&
            (scope[t.a].owner==m.owner || scope[t.b].owner==m.owner);
    }
};

struct Typed {
    Document d;
    Arena arena;
    Trace v;
    const Type *types;
    const Witness *w;
    const U *roots;
    static constexpr U PROP=0, NAT=1, SET=2;

    HD Typed(Document doc, Arena a, const U *p) : d(doc), arena(a),
        v(d.h,a.terms,reinterpret_cast<const Step*>(p+d.steps),p+d.sets),
        types(reinterpret_cast<const Type*>(p+d.types)),
        w(reinterpret_cast<const Witness*>(p+d.witnesses)), roots(p+d.roots) {}

    HD bool type(U i) const {
        Type t=types[i];
        return i<3 ? !t.from && !t.to : t.from<i && t.to<i;
    }
    HD bool split(U i, U &a, U &b) const {
        if (i<3 || i>=d.ntypes) return false;
        a=types[i].from; b=types[i].to;
        return a<i && b<i;
    }
    HD bool arrow(U i,U a,U b) const {
        return i>=3 && i<d.ntypes && types[i].from==a && types[i].to==b;
    }
    HD U domain() const {return d.h.theory ? SET : NAT;}

    // Decompose exactly one fresh instance of each polymorphic signature.
    // Repeated slots compare type IDs, not hashes or unification hints.
    HD bool signature(U op,U t) const {
        if (op==AT_ZERO) return t==NAT;
        if (op==AT_FALSE) return t==PROP;
        U f,r,g,s,x,y,a,b,c;
        if (!split(t,f,r)) return false;
        switch (op) {
        case AT_I: return f==r;
        case AT_SUCC: return f==NAT && r==NAT;
        case AT_NATP: return f==NAT && r==PROP;
        case AT_FORALL: case AT_EXISTS: return arrow(f,domain(),PROP) && r==PROP;
        case AT_EQ: return arrow(r,f,PROP);
        case AT_IMP: case AT_OR: case AT_AND: return f==PROP && arrow(r,PROP,PROP);
        case AT_LE: case AT_LT: return f==NAT && arrow(r,NAT,PROP);
        case AT_PLUS: case AT_SUB: case AT_MUL: return f==NAT && arrow(r,NAT,NAT);
        case AT_MEM: return f==SET && arrow(r,SET,PROP);
        case AT_K: return split(r,g,s) && s==f;
        case AT_B: // (b -> c) -> (a -> b) -> a -> c
            return split(f,b,c) && split(r,g,s) && split(s,a,y) && y==c && arrow(g,a,b);
        case AT_C: case AT_S:
            return split(f,a,x) && split(x,b,c) && split(r,g,s) && arrow(s,a,c)
                && (op==AT_C ? g==b : arrow(g,a,b));
        case AT_PHI:
            return split(f,a,x) && split(x,b,c) && c==PROP && split(r,g,s) && arrow(g,NAT,a)
                && split(s,x,y) && arrow(x,NAT,b) && arrow(y,NAT,PROP);
        default: return false;
        }
    }
    HD bool witness(U i) const {
        Witness x=w[i];
        if (!arena.visible(x.term,d.id,d.h.theory) || x.type>=d.ntypes) return false;
        Term t=v.t[x.term];
        if (!t.tag) return x.fn==NONE && x.arg==NONE &&
            (t.a==AT_PARAM ? arena.scope[x.term].paramType==x.type : signature(t.a,x.type));
        return x.fn<i && x.arg<i && w[x.fn].term==t.a && w[x.arg].term==t.b
            && arrow(w[x.fn].type,w[x.arg].type,x.type);
    }
    HD U child(U i,bool arg) const {return i>=d.nw ? NONE : (arg ? w[i].arg : w[i].fn);}
    HD bool step(U i) const {
        Step s=v.s[i];
        U root=roots[i];
        if (root>=d.nw || w[root].type!=PROP || w[root].term!=s.prop || !v.step(i)) return false;
        for (U j=0; j<s.len; ++j)
            if (!arena.visible(v.hyps[s.off+j],d.id,d.h.theory)) return false;
        // Check the actual occurrence, not just another use of the same raw term.
        U instance;
        switch (s.op) {
        case OP_AX_FORALL_INST: instance=child(root,true); break;
        case OP_AX_EX_INTRO: instance=child(child(root,false),true); break;
        case OP_FORALL_INTRO: instance=roots[s.a]; break;
        case OP_EX_ELIM: instance=child(child(roots[s.b],false),true); break;
        default: return true;
        }
        U x=child(instance,true);
        return x<d.nw && w[x].type==domain();
    }
};
