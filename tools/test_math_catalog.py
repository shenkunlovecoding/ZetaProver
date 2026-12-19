import tempfile
from pathlib import Path
import unittest

from build_math_catalog import public_steps
from pa_catalog_scope import PA_CORE, LIBRARY


class MathCatalogTests(unittest.TestCase):
    def test_scope_isolated(self):
        self.assertFalse(PA_CORE.includes_source(LIBRARY / 'math/set/algebra/defs.zp'))

    def test_only_real_references_to_expected_module_count(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / 'source.zp'
            client = Path(directory) / 'client.zp'
            source.write_text('alg_a = ax_eq_refl(a)\nalg_b = ax_eq_refl(b)\n')
            base = ('import lib = "source.zp"\nimport other = "other.zp"\n'
                    'x = normalize(@lib::alg_a)\n')
            for ref in ['# @lib::alg_b', 'y = normalize(@other::alg_b)']:
                client.write_text(base + ref)
                with self.assertRaises(SystemExit):
                    public_steps(source, client, 'alg')
            client.write_text(base + 'y = normalize(@lib::alg_b)')
            self.assertEqual(public_steps(source, client, 'alg'), ['alg_a', 'alg_b'])
