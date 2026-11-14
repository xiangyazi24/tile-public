"""Tiny construction checks, deliberately no call/family conclusions."""
import unittest

from sim.core import seed_audit
from sim.mw17 import engine, hosts, legal_same_key_rows, observe, shift4_zs, rep_choice_zo3


class LegalSameKeyRowsTests(unittest.TestCase):
    def test_native_key_and_order(self):
        m = legal_same_key_rows.build()
        S = shift4_zs.system(m)
        words = {n: hosts._word(w) for n, w in m['paths'].items()}
        self.assertEqual(len(m['seed']), 1)
        self.assertTrue(seed_audit(S.physical_system)['seed_stable'])
        self.assertLess(max(x for x, y in S.seed) + 1, S.ell2 / 2)
        self.assertEqual(m['designated_pairs'], {})
        for A in words.values():
            self.assertEqual(hosts.native_validation(S, A)['status'], 'MATCH')
            self.assertEqual(observe._first_h_membership(S, A)['status'], 'MATCH')
            self.assertEqual(engine.ell_glue(A, S.ell2), {'index': 0, 'y': 0, 'sign': 1, 'col2': 3})
        order = [list(words)[n] for n, A, g in engine.order_H(S, [{'path': A} for A in words.values()])]
        self.assertEqual(order, ['W', 'O', 'P'])

    def test_literal_reference_fork_and_rays(self):
        m = legal_same_key_rows.build()
        S = shift4_zs.system(m)
        P = hosts._word(m['paths']['P'])
        ref = hosts._word(m['design']['nominal_W_reference'])
        fork = observe.aligned_geometric_fork(S, P, ref)
        self.assertEqual(fork['delta_old'], m['design']['nominal_W_P_fork_successor_index'])
        self.assertFalse(fork['SIDE_FP'])
        self.assertGreaterEqual(fork['delta_old'], m['design']['nominal_W_pair']['j'] + 2)
        self.assertTrue(engine.ray_hit(25, -4, P))
        self.assertEqual(m['design']['nominal_O_pair']['delta'], [21, -5])
        self.assertEqual(m['design']['nominal_P_pair']['delta'], [22, -6])

    def test_native_pair_visibility_repair(self):
        for variant in legal_same_key_rows.VARIANTS:
            m = legal_same_key_rows.build(variant)
            S = shift4_zs.system(m)
            for label in ('O', 'P'):
                A = hosts._word(m['paths'][label])
                pair = m['design']['nominal_' + label + '_pair']
                six = rep_choice_zo3.six_properties(S, A, pair)
                self.assertEqual(six['legal'], variant == 'visible-pair-repair')


if __name__ == '__main__':
    unittest.main()
