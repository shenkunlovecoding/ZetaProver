import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import math_image
from zetaprover import Proof, all_, app, ex, imp, mem, pair, sub, theory


@theory('zf')
def project(p, side):
    left, right = app('P', 'x'), app('Q', 'x')
    with p.theorem('project', ex('x', pair(left, right))) as t:
        h, = t.hyps
        with p.witness(h, 'y') as w:
            body, = w.hyps
            w.show(p.exists(ex('x', (left, right)[side]), 'y', p.proj(body, side)))
        t.show(w.result)


class DslTests(unittest.TestCase):
    def test_batch_isolation(self):
        left, right = project(0), project(1)
        self.assertIn('ax_and_left', left.source())
        self.assertIn('ax_and_right', right.source())
        self.assertEqual(left.source(), project(0).source())
        self.assertEqual(left.source().count('finish_witness('), 1)
        with self.assertRaisesRegex(ValueError, 'another proof'):
            right.gen('x', left.assume('A'))

    def test_nested_deductions_and_reuse(self):
        p = Proof('pa')
        with p.theorem('combine', 'P') as t:
            a, = t.hyps
            with p.assuming('Q') as b:
                q, = b.hyps
                b.show(p.conj(a, q))
            t.show(b.result)
        self.assertEqual(t.result.p, imp('P', imp('Q', pair('P', 'Q'))))
        with p.theorem('again', 'P', 'Q') as use:
            use.show(p.apply(t.result, *use.hyps))
        self.assertIn('specialize(@combine, ', p.source())
        self.assertEqual(use.result.p, t.result.p)

    def test_specialization(self):
        p = Proof('zfc')
        h = p.assume(all_('x', imp(mem('x', 'a'), mem('x', 'b'))))
        self.assertEqual(p.apply(h, 'y', p.assume(mem('y', 'a'))).p, mem('y', 'b'))
        with self.assertRaises(ValueError):
            p.apply(h, 'z', p.assume(mem('y', 'a')))
        with self.assertRaisesRegex(ValueError, 'capture'):
            sub(ex('z', mem('x', 'z')), 'x', 'z')
        bound = ex('x', mem('x', 'z'))
        self.assertEqual(sub(bound, 'x', 'y'), bound)

    def test_bad_blocks_do_not_publish(self):
        p = Proof()
        with self.assertRaisesRegex(ValueError, 'missing show'):
            with p.theorem('empty', 'P'):
                pass
        with self.assertRaisesRegex(ValueError, 'already'):
            with p.theorem('twice', 'P') as t:
                t.show(t.hyps[0])
                t.show(t.hyps[0])
        self.assertFalse(p.exports)
        with self.assertRaises(ValueError):
            p.source()

    def test_replay_generated_clients(self):
        root = Path(__file__).resolve().parents[1]
        with tempfile.TemporaryDirectory() as tmp:
            files = []
            for side in (0, 1):
                module = Path(tmp) / 'lib' / f'{side}.zp'
                example = Path(tmp) / 'examples' / f'{side}.zp'
                project(side).write(module, example=example)
                files.extend([module, example])
            subprocess.run(['cargo', 'run', '-q', '--', 'batch', *files], cwd=root, check=True)

    def test_existing_image_module_and_client_are_byte_identical(self):
        with tempfile.TemporaryDirectory() as tmp:
            lib = Path(tmp) / 'library' / math_image.DIR
            ex = Path(tmp) / 'examples' / math_image.DIR
            with patch.multiple(math_image, LIB=lib, EX=ex):
                math_image.basic(False)
            for directory, original in [(lib, math_image.LIB), (ex, math_image.EX)]:
                self.assertEqual((directory / 'image_basic.zp').read_bytes(),
                                 (original / 'image_basic.zp').read_bytes())
