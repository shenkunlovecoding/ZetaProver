"""SetAlgebra input language: algebraic laws over implicit graph witnesses."""


def eq(name, left, right, *guards):
    return name, 'Ext', (left, right), guards


def sub(name, left, right, *guards):
    return name, 'Subset', (left, right), guards


def apart(name, left, right, *guards):
    return name, 'Disjoint', (left, right), guards


def void(name, term, *guards):
    return name, 'Empty', (term,), guards


ab = ('Subset', 'a', 'b')
bc = ('Subset', 'b', 'c')
ac = ('Subset', 'a', 'c')
cd = ('Subset', 'c', 'd')
ca = ('Subset', 'c', 'a')
cb = ('Subset', 'c', 'b')
dis = ('Disjoint', 'a', 'b')
dis_ac = ('Disjoint', 'a', 'c')
dis_bc = ('Disjoint', 'b', 'c')

def laws(a, b, c, d, e, s):
    return {
        'lattice': [
            eq('union_comm', a | b, b | a),
            eq('inter_comm', a & b, b & a),
            eq('union_assoc', (a | b) | c, a | (b | c)),
            eq('inter_assoc', (a & b) & c, a & (b & c)),
            eq('union_idem', a | a, a),
            eq('inter_idem', a & a, a),
            eq('inter_absorb', a & (a | b), a),
            eq('union_absorb', a | (a & b), a),
            eq('union_interchange', (a | b) | (c | d), (a | c) | (b | d)),
            eq('inter_interchange', (a & b) & (c & d), (a & c) & (b & d)),
            eq('union_repeated', (a | b) | (a | c), a | (b | c)),
            eq('inter_repeated', (a & b) & (a & c), a & (b & c)),
        ],
        'distribution': [
            eq('inter_union_distrib', a & (b | c), (a & b) | (a & c)),
            eq('union_inter_distrib', a | (b & c), (a | b) & (a | c)),
            eq('union_inter_distrib_right', (a & b) | c, (a | c) & (b | c)),
            eq('inter_union_distrib_right', (a | b) & c, (a & c) | (b & c)),
            eq('union_diff_distrib', (a | b) - c, (a - c) | (b - c)),
            eq('inter_diff_distrib', (a & b) - c, (a - c) & (b - c)),
            eq('inter_diff_assoc', a & (b - c), (a & b) - c),
            eq('diff_inter_assoc', (a - b) & c, (a & c) - b),
            eq('inter_symdiff_distrib', a & (b ^ c), (a & b) ^ (a & c)),
            eq('symdiff_diff_distrib', (a ^ b) - c, (a - c) ^ (b - c)),
        ],
        'subset': [
            sub('subset_trans', a, c, ab, bc),
            sub('inter_left', a & b, a),
            sub('inter_right', a & b, b),
            sub('union_left', a, a | b),
            sub('union_right', b, a | b),
            sub('inter_glb', c, a & b, ca, cb),
            sub('union_lub', a | b, c, ac, bc),
            sub('inter_subset_union', a & b, a | b),
            sub('diff_subset', a - b, a),
            sub('symdiff_subset', a ^ b, a | b),
            sub('subset_left_union_inter', (a & b) | (a & c), a),
            sub('subset_right_inter_union', a, (a | b) & (a | c)),
            sub('inter_diff_subset', (a & c) - (b & c), a - b),
            sub('union_diff_subset', (a | c) - (b | c), a - b),
            sub('diff_union_bound', a - c, (a - b) | (b - c)),
        ],
        'monotone': [
            sub('union_mono', a | c, b | d, ab, cd),
            sub('inter_mono', a & c, b & d, ab, cd),
            sub('diff_mono', a - d, b - c, ab, cd),
            sub('union_mono_left', a | c, b | c, ab),
            sub('inter_mono_left', a & c, b & c, ab),
            sub('diff_mono_left', a - c, b - c, ab),
            sub('diff_anti_right', c - b, c - a, ab),
            sub('diff_of_subset', a - c, b, ab),
            sub('inter_of_subset', a & c, b, ab),
            sub('union_of_subset', a, b | c, ab),
            eq('union_eq_of_subset', a | b, b, ab),
            eq('inter_eq_of_subset', a & b, a, ab),
            eq('symdiff_eq_of_subset', a ^ b, b - a, ab),
            eq('diff_union_of_subset', (b - a) | a, b, ab),
            eq('diff_diff_of_subset', b - (b - a), a, ab),
        ],
        'difference': [
            eq('diff_union', a - (b | c), (a - b) & (a - c)),
            eq('diff_inter', a - (b & c), (a - b) | (a - c)),
            eq('diff_diff', a - (b - c), (a - b) | (a & c)),
            eq('diff_diff_inter', a - (a - b), a & b),
            eq('diff_diff_union', (a - b) - c, a - (b | c)),
            eq('diff_comm', (a - b) - c, (a - c) - b),
            eq('diff_idem', (a - b) - b, a - b),
            eq('diff_absorb_inter', a - (a & b), a - b),
            eq('diff_absorb_union', (a | b) - b, a - b),
            eq('diff_absorb_diff', a - (b - a), a),
            eq('diff_inter_self', (a - b) & a, a - b),
            eq('union_diff_self', (a - b) | b, a | b),
            eq('diff_partition', (a - b) | (a & b), a),
            eq('diff_two_sides', (a - b) - (a - c), (a & c) - b),
            eq('diff_change_bound', (a | b) - (a | c), b - (a | c)),
            eq('diff_subtrahend', (a & b) - (a & c), (a & b) - c),
        ],
        'complement': [
            eq('complement_union', a | (c - a), c, ac),
            eq('complement_intersect_union', (a | b) & (c - b), a - b, ac),
            eq('complement_absorption', (a | (c - b)) & b, a & b),
            eq('complement_diff', (c - b) - (c - a), a - b, ac),
            eq('complement_of_diff', c - (a - b), (c - a) | b, bc),
            eq('complement_of_inter_diff', c - (a & (c - b)), (c - a) | b, bc),
            eq('complement_union_diff', (c - a) | (a - b), c - (a & b), ac),
            eq('complement_symdiff', (c - a) ^ (c - b), a ^ b, ac, bc),
            eq('symdiff_complement', a ^ (c - a), c, ac),
        ],
        'empty': [
            sub('empty_least', e, a),
            eq('union_empty', a | e, a),
            eq('inter_empty', a & e, e),
            eq('diff_empty', a - e, a),
            eq('empty_diff', e - a, e),
            eq('symdiff_empty', a ^ e, a),
            void('diff_self_empty', a - a),
            void('diff_subset_empty', a - b, ab),
            void('symdiff_self_empty', a ^ a),
            void('inter_disjoint_empty', a & b, dis),
            void('inter_diff_empty', (a - b) & b),
            void('union_empty_of_empty', a | b, ('Empty', 'a'), ('Empty', 'b')),
            void('subset_empty', a, ab, ('Empty', 'b')),
        ],
        'disjoint': [
            apart('disjoint_symm', b, a, dis),
            apart('disjoint_empty', a, e),
            apart('disjoint_diff', a, b - a),
            apart('disjoint_diff_diff', a - b, b - a),
            apart('disjoint_inter_diff', a & b, a - b),
            apart('disjoint_symdiff_inter', a ^ b, a & b),
            apart('disjoint_subset', c, b, ca, dis),
            apart('disjoint_subsets', a, c, ab, cd, ('Disjoint', 'b', 'd')),
            apart('disjoint_union', a | b, c, dis_ac, dis_bc),
            apart('disjoint_inter', a & c, b, dis),
            apart('disjoint_symdiff', a ^ b, c, dis_ac, dis_bc),
            eq('diff_of_disjoint', a - b, a, dis),
            eq('symdiff_of_disjoint', a ^ b, a | b, dis),
            eq('union_inter_of_disjoint', (a | b) & c, b & c, dis_ac),
            eq('union_diff_of_disjoint', (a | b) - a, b, dis),
            void('disjoint_self_empty', a, ('Disjoint', 'a', 'a')),
        ],
        'singleton': [
            sub('insert_contains', s, a | s),
            sub('insert_extends', a, a | s),
            sub('insert_mono', a | s, b | s, ab),
            sub('erase_mono', a - s, b - s, ab),
            eq('insert_idem', (a | s) | s, a | s),
            eq('erase_idem', (a - s) - s, a - s),
            eq('erase_insert', (a | s) - s, a - s),
            eq('insert_erase', (a - s) | s, a | s),
            eq('insert_inter', (a | s) & (b | s), (a & b) | s),
            eq('erase_union', (a | b) - s, (a - s) | (b - s)),
            eq('erase_inter', (a & b) - s, (a - s) & (b - s)),
            apart('erase_disjoint', a - s, s),
            eq('toggle_twice', (a ^ s) ^ s, a),
            sub('single_subset_of_mem', s, a, ('Mem', 'a')),
            eq('insert_of_mem', a | s, a, ('Mem', 'a')),
            eq('inter_single_of_mem', a & s, s, ('Mem', 'a')),
            eq('insert_erase_of_mem', (a - s) | s, a, ('Mem', 'a')),
            eq('toggle_of_mem', a ^ s, a - s, ('Mem', 'a')),
            apart('single_disjoint_of_not_mem', s, a, ('NotMem', 'a')),
            eq('erase_of_not_mem', a - s, a, ('NotMem', 'a')),
            eq('erase_insert_of_not_mem', (a | s) - s, a, ('NotMem', 'a')),
            eq('toggle_of_not_mem', a ^ s, a | s, ('NotMem', 'a')),
        ],
        'symmetric': [
            eq('symdiff_comm', a ^ b, b ^ a),
            eq('symdiff_assoc', (a ^ b) ^ c, a ^ (b ^ c)),
            eq('symdiff_cancel', (a ^ b) ^ b, a),
            eq('symdiff_diff_union', a ^ b, (a - b) | (b - a)),
            eq('symdiff_union_inter', a ^ b, (a | b) - (a & b)),
            eq('symdiff_inter_union', (a ^ b) | (a & b), a | b),
            eq('symdiff_left_inter', (a ^ b) & a, a - b),
            eq('symdiff_left_diff', (a ^ b) - a, b - a),
            eq('diff_symdiff', a - (a ^ b), a & b),
            eq('symdiff_inter', a ^ (a & b), a - b),
            eq('symdiff_union', a ^ (a | b), b - a),
            eq('symdiff_partition', (a - b) ^ (a & b), a),
            eq('symdiff_combine', (a ^ b) ^ (b ^ c), a ^ c),
            sub('symdiff_triangle', a ^ c, (a ^ b) | (b ^ c)),
            sub('symdiff_inter_bound', (a & c) ^ (b & c), a ^ b),
            sub('symdiff_union_bound', (a | c) ^ (b | c), a ^ b),
        ],
    }
