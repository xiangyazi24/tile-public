"""Small literal-construction tests; no raw calls or first-height census."""
import unittest

from sim.core import seed_audit
from sim.mw17 import admitted_same_key_rows, engine, hosts, observe, rep_choice_zo3, shift4_zs


class AdmittedSameKeyRowsTests(unittest.TestCase):
    variant = 'C4c'

    def setUp(self):
        self.model = admitted_same_key_rows.build(self.variant)
        self.S = shift4_zs.system(self.model)
        self.words = {n: hosts._word(A) for n, A in self.model['paths'].items()}

    def test_native_words_key_order_and_rep(self):
        self.assertEqual(self.model['designated_pairs'], {})
        self.assertTrue(seed_audit(self.S.physical_system)['seed_stable'])
        self.assertEqual(self.model['seed'], [[0, 0, 'Seed']])
        for name, A in self.words.items():
            self.assertEqual(hosts.native_validation(self.S, A)['status'], 'MATCH')
            self.assertEqual(observe._first_h_membership(self.S, A)['status'], 'MATCH')
            self.assertEqual(engine.ell_glue(A, self.S.ell2), {'index': 0, 'y': 0, 'sign': 1, 'col2': 3})
            pair = self.model['design']['nominal_' + name + '_pair']
            self.assertTrue(rep_choice_zo3.six_properties(self.S, A, pair)['legal'])
            pairs = engine.rep_pairs(self.S, A, m=self.S.m)[0]
            self.assertEqual([(r['i'], r['j']) for r in pairs], [(pair['i'], pair['j'])])
        ordered = [list(self.words)[i] for i, _, _ in engine.order_H(
            self.S, [{'path': A} for A in self.words.values()])]
        self.assertEqual(ordered, ['W', 'O', 'P'])

    def test_two_earlier_branch_changes_are_physical(self):
        W = self.words['W']
        pos = {p: (i, t) for i, (p, t) in enumerate(W)}
        self.assertTrue(pos[(8, -3)][1].startswith('Block'))
        self.assertLess(pos[(8, -3)][0], pos[(7, -3)][0])
        self.assertNotEqual(tuple(self.model['table_NESW'][pos[(8, -3)][1]]), tuple(self.model['table_NESW']['OX00']))
        self.assertIsNone(self.model['table_NESW']['W45'][1])
        self.assertIsNotNone(self.model['table_NESW']['W48'][0])

    def test_nominal_retained_branch_fork_and_visibility(self):
        ref = hosts._word(self.model['design']['nominal_W_reference'])
        fork = observe.aligned_geometric_fork(self.S, self.words['P'], ref)
        self.assertEqual(fork['delta_old'], self.model['design']['nominal_W_P_fork_successor_index'])
        self.assertFalse(fork['SIDE_FP'])
        k = self.model['design']['nominal_expected_cutoffs']
        self.assertGreater(k['W'], k['O'])
        self.assertGreaterEqual(fork['delta_old'], k['W'] + 2)
        self.assertTrue(engine.ray_hit(25, -4, self.words['P']))


class FinalAdmittedSameKeyRowsTests(AdmittedSameKeyRowsTests):
    variant = 'C4d'

    def test_second_entry_blocked_and_period_relocated(self):
        for A in self.words.values():
            pos = {p: (i, t) for i, (p, t) in enumerate(A)}
            self.assertEqual(pos[(8, -4)][1], 'BlockD03')
            self.assertLess(pos[(8, -4)][0], pos[(7, -4)][0])
            self.assertIn(((10, -5), 'W50'), A)
            self.assertIn(((11, -5), 'W51'), A)
        rows = self.model['table_NESW']
        self.assertNotEqual(tuple(rows['BlockD03']), tuple(rows['OX01']))


if __name__ == '__main__':
    unittest.main()
