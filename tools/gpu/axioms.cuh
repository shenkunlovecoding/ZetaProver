#pragma once
// Experimental shape checker only. The caller validates the full term arena
// and empty hypothesis set. No sort inference or sep/repl mode checking here.
// Include after export/tags.h, HD, U and Term { U tag, a, b; }.
namespace zp_ax {
struct Schema {
    unsigned short begin, end;
    unsigned char policy; // bits 0..2: PA/ZF/ZFC; bit 3: classical
};

#ifdef __CUDA_ARCH__
#define ZP_AX_TABLE static __device__ __constant__
#else
#define ZP_AX_TABLE static constexpr
#endif
#include "templates/program.inc"
#undef ZP_AX_TABLE

// Use named registers rather than a dynamically indexed local-memory array.
static_assert(MaxPending <= 4, "increase stack for new axiom templates");
struct Slots {
    U a, b, c, d;
    HD U get(U i) const { return i == 0 ? a : i == 1 ? b : i == 2 ? c : d; }
    HD void put(U i, U v) {
        if (i == 0) a = v;
        else if (i == 1) b = v;
        else if (i == 2) c = v;
        else d = v;
    }
};
} // namespace zp_ax

HD inline bool axiom(const Term *terms, U nt, U prop, U op, U theory, U classical) {
    const U index = op - OP_AX_FALSE_ELIM;
    if (index >= zp_ax::Count || theory > 2 || prop >= nt) return false;
    const auto s = zp_ax::schemas[index];
    if (!(s.policy & (1u << theory)) || ((s.policy & 8) && !theory && !classical))
        return false;

    // One-byte prefix instructions: APP(first child 0/1), SLOT(2..5),
    // ATOM(8 + tag). Only the generated program controls the pending depth.
    zp_ax::Slots pending{}, bound{nt, nt, nt, nt};
    U depth = 0, id = prop;
    for (U pc = s.begin; pc < s.end; ++pc) {
        const U ins = zp_ax::code[pc];
        if (ins < 2) {
            const Term t = terms[id];
            if (t.tag != 1 || t.a >= id || t.b >= id) return false;
            pending.put(depth++, ins ? t.a : t.b);
            id = ins ? t.b : t.a;
            continue;
        }
        if (ins < 6) {
            const U old = bound.get(ins - 2);
            if (old != nt && old != id) return false;
            bound.put(ins - 2, id);
        } else {
            const Term t = terms[id];
            if (t.tag != 0 || t.a != ins - 8 || t.b != 0) return false;
        }
        if (!depth) return pc + 1 == s.end;
        id = pending.get(--depth);
    }
    return false;
}
