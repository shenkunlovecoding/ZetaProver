import unittest
from search_library import catalogs, parse, render, search


class SearchTests(unittest.TestCase):
    def test_round_trip(self):
        for entry in catalogs():
            text = entry['expected_rpn']
            self.assertEqual(render(parse(text)), text)

    def test_shared_capture(self):
        rows = list(search(catalogs(), theory='pa', name='logic.imp_composition',
                           premises=[parse('(?a ?b →)'), parse('(?b ?c →)')],
                           conclusion='?c'))
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]['remaining_premises'], ['p'])
        self.assertFalse(list(search(catalogs(), name='logic.imp_composition',
                                     premises=[parse('(?a ?a →)')])))

    def test_specialization(self):
        rows = list(search(catalogs(), name='logic.imp_composition', parameters=['p','q','r'],
                           premises=[parse('((a b ∧) c →)')], conclusion='d'))
        self.assertEqual(rows[0]['remaining_premises'], ['(c d →)', '(a b ∧)'])

    def test_permissions(self):
        self.assertFalse(list(search(catalogs(), theory='zf', name='set.choice.')))
        self.assertTrue(list(search(catalogs(), theory='zfc', name='set.choice.')))
        self.assertTrue(list(search(catalogs(), theory='zfc', name='set.cantor')))

    def test_bad_group(self):
        for bad in ('()', '(x', 'x)', 'x y', ''):
            with self.assertRaises(ValueError):
                parse(bad)

    def test_foundation(self):
        entries = list(search(catalogs(), theory='zf', name='foundation.'))
        self.assertGreaterEqual(len(entries), 127)
        self.assertFalse(list(search(catalogs(), theory='pa', name='foundation.')))
        self.assertIn('bex_unique_eq', {e['step'] for e in entries})


if __name__ == '__main__':
    unittest.main()
