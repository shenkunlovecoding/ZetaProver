#pragma once
#include <algorithm>
#include <cstring>
#include <fstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include "typed.cuh"

inline void require(bool ok, const char *why) {
    if (!ok) {
        fprintf(stderr,"invalid input: %s\n",why);
        exit(2);
    }
}

struct Input {
    std::vector<U> words;
    size_t pos=0;
    explicit Input(const char *path) {
        std::ifstream in(path,std::ios::binary|std::ios::ate);
        auto n=in.tellg();
        require(n>0 && n<=1ll<<30 && n%4==0,"file size");
        words.resize(n/4);
        in.seekg(0);
        require(bool(in.read(reinterpret_cast<char*>(words.data()),n)),"short read");
    }
    template<class T> T take() {
        static_assert(sizeof(T)%4==0);
        require(words.size()-pos>=sizeof(T)/4,"truncated record");
        T value;
        memcpy(&value,words.data()+pos,sizeof(T));
        pos+=sizeof(T)/4;
        return value;
    }
    bool done() const {return pos==words.size();}
};

struct Key {
    U theory,owner,tag,a,b;
    bool operator==(const Key &x) const {
        return theory==x.theory && owner==x.owner && tag==x.tag && a==x.a && b==x.b;
    }
};
struct Hash {
    size_t operator()(Key x) const {
        size_t h=x.theory;
        for (U v:{x.owner,x.tag,x.a,x.b}) h=h*1000003+v;
        return h;
    }
};

// The untrusted producer never chooses global IDs, owners or offsets.
struct Batch {
    std::vector<Term> terms;
    std::vector<Scope> scope;
    std::vector<Document> docs;
    std::vector<U> data;
    size_t local=0,steps=0,witnesses=0;
    std::unordered_map<Key,U,Hash> index;

    template<class T> void append(const T& x) {
        size_t n=data.size();
        data.resize(n+sizeof(T)/4);
        memcpy(data.data()+n,&x,sizeof(T));
    }
    void add(Input& raw,Input& sorts,bool share) {
        Document d{};
        Header& h=d.h;
        h=raw.take<Header>();
        d.id=docs.size();
        d.ntypes=sorts.take<U>(); d.nw=sorts.take<U>();
        require(h.nt && h.ns && h.root==h.ns-1 && h.goal<h.nt && h.theory<=2 && h.classical<=1
                && d.ntypes>=3 && d.nw && 3ull*h.nt+6ull*h.ns+h.nh<=raw.words.size()-raw.pos
                && 2ull*d.ntypes+4ull*d.nw+h.ns<=sorts.words.size()-sorts.pos,"header");
        local+=h.nt; steps+=h.ns; witnesses+=d.nw;
        std::vector<U> ids;
        std::unordered_set<U> seen;
        auto id=[&](U i){require(i<ids.size(),"term reference"); return ids[i];};
        for (U i=0;i<h.nt;++i) {
            Term t=raw.take<Term>();
            U owner=NONE;
            if (t.tag==1) {
                t.a=id(t.a); t.b=id(t.b);
                if (scope[t.a].owner!=NONE || scope[t.b].owner!=NONE) owner=d.id;
            } else {
                require(!t.tag && t.a<=AT_MEM && (t.a ? !t.b : t.b!=0),"atom");
                if (t.a==AT_PARAM) owner=d.id;
            }
            Key key{h.theory,share ? owner : d.id,t.tag,t.a,t.b};
            auto entry=index.emplace(key,U(terms.size()));
            if (entry.second) {
                terms.push_back(t);
                scope.push_back({h.theory,owner,NONE});
            }
            U global=entry.first->second;
            require(seen.insert(global).second,"duplicate raw term");
            ids.push_back(global);
        }
        h.goal=id(h.goal);
        d.steps=data.size();
        U used=0;
        std::vector<bool> start(h.nh);
        for (U i=0;i<h.ns;++i) {
            Step s=raw.take<Step>();
            s.prop=id(s.prop);
            require(s.off==used && s.len<=h.nh-used,"hypothesis layout");
            if (s.len) start[used]=true;
            used+=s.len;
            append(s);
        }
        require(used==h.nh,"unused hypothesis");
        d.sets=data.size();
        size_t begin=data.size();
        U prev=0;
        for (U i=0;i<h.nh;++i) {
            U x=raw.take<U>();
            require(start[i] || x>prev,"hypothesis order");
            if (start[i]) {
                std::sort(data.begin()+begin,data.end());
                begin=data.size();
            }
            data.push_back(id(x));
            prev=x;
        }
        std::sort(data.begin()+begin,data.end());
        d.types=data.size();
        for (U i=0;i<d.ntypes;++i) append(sorts.take<Type>());
        d.witnesses=data.size();
        for (U i=0;i<d.nw;++i) {
            Witness w=sorts.take<Witness>();
            w.term=id(w.term);
            const Term& t=terms[w.term];
            if (!t.tag && t.a==AT_PARAM && scope[w.term].paramType==NONE)
                scope[w.term].paramType=w.type;
            append(w);
        }
        d.roots=data.size();
        for (U i=0;i<h.ns;++i) data.push_back(sorts.take<U>());
        docs.push_back(d);
    }

    Batch(Input& raw,Input& sorts,bool share) {
        while (!raw.done()) add(raw,sorts,share);
        require(sorts.done(),"extra witness records");
        for (auto& d:docs) d.h.nt=terms.size();
        index.clear();
    }
};
