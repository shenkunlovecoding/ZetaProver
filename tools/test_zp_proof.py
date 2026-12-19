import unittest
from zp_proof import compact


class CompactTests(unittest.TestCase):
    def test_chain(self):
        lines = ['a = inst(@lib::r, x)', 'b = mp(@h, @a)', 'c = inst(@b, y)']
        result = compact(lines)
        self.assertEqual(result, ['c = specialize(@lib::r, x, @h, y)'])
        self.assertEqual(compact(result), result)
        self.assertEqual(compact(lines, {'a', 'b'}), lines)

    def test_shared_or_commented(self):
        lines = ['a = inst(@u, x)', 'b = mp(@p, @a)', 'c = mp(@q, @a)']
        self.assertEqual(compact(lines), lines)
        lines = [lines[0], '# comment', lines[1]]
        self.assertEqual(compact(lines), lines)

    def test_witness_pair(self):
        lines = ['h = assume_exists(@e, x)', 'u = unfold_exists(@h, @e, x)',
                 'b = deduct_hyp(@r, @h)', 'z = ex_elim_infer(x, R, @e, @b)']
        self.assertEqual(compact(lines), ['u = witness(@e, x)', 'z = finish_witness(@e, x, @r)'])
        lines[-1] = 'z = ex_elim_infer(y, R, @e, @b)'
        self.assertEqual(compact(lines), lines)
